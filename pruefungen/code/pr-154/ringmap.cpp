// Method 2: time map of the full ring (2n cities, 6n unknowns) over time tau with Radau IIA collocation,
// with exact derivative of the discrete map.  -DREAL=0 double, 1 long double, 2 __float128
// usage: ringmap params tableau state.txt tau steps out_prefix want_jacobian threads
// state.txt: 6n numbers (p v u of M, p v u of C, pair by pair). Writes prefix.phi (text), prefix.f (text), prefix.jac (double, row major)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <fstream>
#include <thread>
#if REAL==2
#include <quadmath.h>
typedef __float128 T; static T rd(const char*s){return strtoflt128(s,0);} static T ab(T x){return x<0?-x:x;}
static std::string str(T x){char b[80];quadmath_snprintf(b,80,"%.36Qe",x);return b;} static const double TOL=1e-31;
#elif REAL==1
typedef long double T; static T rd(const char*s){return strtold(s,0);} static T ab(T x){return x<0?-x:x;}
static std::string str(T x){char b[80];snprintf(b,80,"%.21Le",x);return b;} static const double TOL=1e-17;
#else
typedef double T; static T rd(const char*s){return strtod(s,0);} static T ab(T x){return x<0?-x:x;}
static std::string str(T x){char b[80];snprintf(b,80,"%.17e",x);return b;} static const double TOL=1e-14;
#endif
using namespace std;
typedef vector<T> V;
static const int SM=5,DM=3*SM,CM=1+3+SM;
int n2,s; T P[2][5],AA[SM][SM];
static void solve(int n,int m,T a[DM][DM],T b[DM][CM]){
  for(int k=0;k<n;k++){int p=k;for(int i=k+1;i<n;i++)if(ab(a[i][k])>ab(a[p][k]))p=i;
    if(p!=k){for(int j=k;j<n;j++)swap(a[p][j],a[k][j]);for(int j=0;j<m;j++)swap(b[p][j],b[k][j]);}
    T d=1/a[k][k]; for(int i=k+1;i<n;i++){T q=a[i][k]*d;if(q==0)continue;for(int j=k+1;j<n;j++)a[i][j]-=q*a[k][j];for(int j=0;j<m;j++)b[i][j]-=q*b[k][j];}}
  for(int k=n-1;k>=0;k--)for(int j=0;j<m;j++){T x=b[k][j];for(int i=k+1;i<n;i++)x-=a[k][i]*b[i][j];b[k][j]=x/a[k][k];}
}
// one city: columns of b: residual correction, d/dy0 (3), d/dphi_stage (s)
static void city(const T*p,const T*y0,const T*Y,const T*ph,T h,T b[DM][CM]){
  T a[DM][DM],f[3][SM]; T A=p[0],F=p[1],B=p[2],r=p[3],e=p[4];
  for(int j=0;j<s;j++){T J=Y[j]*ph[j]; f[0][j]=A*(1-Y[j])-F*(J-1)+B*(Y[2*s+j]-1); f[1][j]=r*(J-Y[s+j]); f[2][j]=e*(Y[s+j]-Y[2*s+j]);}
  for(int q=0;q<3;q++)for(int i=0;i<s;i++){int R=q*s+i; for(int j=0;j<3*s;j++)a[R][j]=0; a[R][R]=1; T z=y0[q]-Y[R];
    for(int j=0;j<s;j++){T g=h*AA[i][j]; z+=g*f[q][j];
      if(q==0){a[R][j]+=g*(A+F*ph[j]);a[R][2*s+j]-=g*B;b[R][4+j]=-g*F*Y[j];}
      if(q==1){a[R][j]-=g*r*ph[j];a[R][s+j]+=g*r;b[R][4+j]=g*r*Y[j];}
      if(q==2){a[R][s+j]-=g*e;a[R][2*s+j]+=g*e;b[R][4+j]=0;}}
    b[R][0]=z; for(int k=0;k<3;k++)b[R][1+k]=(k==q);}
  solve(3*s,4+s,a,b);
}
int main(int c,char**w){
  string q; {ifstream f(w[1]); int n; f>>n; n2=2*n; for(auto&a:P)for(T&x:a){f>>q;x=rd(q.c_str());}}
  {ifstream f(w[2]); f>>s; for(int i=0;i<s;i++)for(int j=0;j<s;j++){f>>q;AA[i][j]=rd(q.c_str());}}
  V y(3*n2); {ifstream f(w[3]); for(T&x:y){f>>q;x=rd(q.c_str());} if(!f){puts("bad state");return 1;}}
  T tau=rd(w[4]); int N=atoi(w[5]); string pre=w[6]; bool jac=atoi(w[7]); int th=atoi(w[8]); T h=tau/N; int D=3*n2;
  V Y(n2*3*s),W; if(jac){W.assign((size_t)D*D,0);for(int i=0;i<D;i++)W[(size_t)i*D+i]=1;}
  vector<vector<T>> bb(n2,vector<T>(DM*CM)); vector<double> maxit; int worst=0; double wl=0;
  for(int st=0;st<N;st++){
    for(int i=0;i<n2;i++)for(int k=0;k<3;k++)for(int j=0;j<s;j++)Y[(i*3+k)*s+j]=y[3*i+k];
    int it=0; for(;it<40;it++){
      double err=0; vector<T> dv(s,0),all(n2*3*s);
      vector<thread> tt; for(int t=0;t<th;t++)tt.emplace_back([&,t]{for(int i=t;i<n2;i+=th){int pr=(i+n2-1)%n2; city(P[i&1],&y[3*i],&Y[i*3*s],&Y[pr*3*s+s],h,(T(*)[CM])bb[i].data());}}); for(auto&t:tt)t.join();
      for(int pass=0;pass<2;pass++)for(int i=0;i<n2;i++){T(*b)[CM]=(T(*)[CM])bb[i].data(); T*o=&all[i*3*s];
        for(int R=0;R<3*s;R++){T z=b[R][0];for(int j=0;j<s;j++)z+=b[R][4+j]*dv[j];o[R]=z;} for(int j=0;j<s;j++)dv[j]=o[s+j];}
      for(size_t i=0;i<Y.size();i++){Y[i]+=all[i];err=max(err,(double)(ab(all[i])/(ab(Y[i])+T(1e-3))));}
      if(err<TOL)break; if(it>8&&err<1e3*TOL&&err>=wl*0.5){break;} wl=err; }
    if(it>=40){printf("no convergence step %d err %g\n",st,wl);return 2;} worst=max(worst,it);
    if(jac){ // derivative at the converged stages
      for(int i=0;i<n2;i++){int pr=(i+n2-1)%n2; city(P[i&1],&y[3*i],&Y[i*3*s],&Y[pr*3*s+s],h,(T(*)[CM])bb[i].data());}
      vector<thread> tt; for(int t=0;t<th;t++)tt.emplace_back([&,t]{
        int lo=(long)D*t/th,hi=(long)D*(t+1)/th,m=hi-lo; vector<T> dv(s*m,0),dn(s*m),nw(3*m);
        for(int pass=0;pass<2;pass++)for(int i=0;i<n2;i++){T(*b)[CM]=(T(*)[CM])bb[i].data();
          for(int j=0;j<s;j++){T*o=&dn[j*m];for(int x=0;x<m;x++)o[x]=0; for(int k=0;k<3;k++){T z=b[s+j][1+k];const T*g=&W[(size_t)(3*i+k)*D+lo];for(int x=0;x<m;x++)o[x]+=z*g[x];}
            for(int k=0;k<s;k++){T z=b[s+j][4+k];const T*g=&dv[k*m];for(int x=0;x<m;x++)o[x]+=z*g[x];}}
          if(pass){for(int j=0;j<3;j++){T*o=&nw[j*m];int R=j*s+s-1;for(int x=0;x<m;x++)o[x]=0; for(int k=0;k<3;k++){T z=b[R][1+k];const T*g=&W[(size_t)(3*i+k)*D+lo];for(int x=0;x<m;x++)o[x]+=z*g[x];}
              for(int k=0;k<s;k++){T z=b[R][4+k];const T*g=&dv[k*m];for(int x=0;x<m;x++)o[x]+=z*g[x];}}
            for(int j=0;j<3;j++)for(int x=0;x<m;x++)W[(size_t)(3*i+j)*D+lo+x]=nw[j*m+x];}
          swap(dv,dn);} });
      for(auto&t:tt)t.join(); }
    for(int i=0;i<n2;i++)for(int k=0;k<3;k++)y[3*i+k]=Y[(i*3+k)*s+s-1];
  }
  {ofstream f(pre+".phi"); for(T x:y)f<<str(x)<<"\n";}
  {ofstream f(pre+".f"); for(int i=0;i<n2;i++){const T*p=P[i&1];T ph=y[3*((i+n2-1)%n2)+1],J=y[3*i]*ph; f<<str(p[0]*(1-y[3*i])-p[1]*(J-1)+p[2]*(y[3*i+2]-1))<<"\n"<<str(p[3]*(J-y[3*i+1]))<<"\n"<<str(p[4]*(y[3*i+1]-y[3*i+2]))<<"\n";}}
  if(jac){vector<double> o(D);FILE*f=fopen((pre+".jac").c_str(),"wb");for(int i=0;i<D;i++){for(int j=0;j<D;j++)o[j]=(double)W[(size_t)i*D+j];fwrite(o.data(),8,D,f);}fclose(f);}
  printf("steps %d stages %d worst newton %d\n",N,s,worst);
}
