// Same as sim.cpp, but with log v and log u as unknowns: v and u stay positive and relatively accurate down to 1e-300 and below.
// Full ring (2n cities, 6n unknowns), SDIRK4(3) of Hairer-Wanner (L-stable, gamma = 1/4), double precision.
// usage: sim params start(6n numbers: pair by pair p v u of M, p v u of C) t_end steps_per_unit(0=adaptive) rtol out_every [final.txt] [profile_out dt_prof t_prof]
// SNAP=1 in the environment: every printed state also goes to final.txt.snap (t, then p, v, u of all cities, double).
// Newton stops when the last correction is below 1e-7 (relative); convergence is quadratic.
// Prints: t, min/max of v over M and over C, max |q-1| over all p,v,u, smallest log v, log u so far.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <algorithm>
using namespace std;
typedef vector<double> V;
int n2; double P[2][5]; double FL=-1;
V Ac, Fc, Bc, rc, ec;
static void rhs(const V&y, V&f){
  const double*p=&y[0],*v=&y[n2],*u=&y[2*n2]; double*fp=&f[0],*fv=&f[n2],*fu=&f[2*n2];
  static V ph; ph.resize(n2); ph[0]=v[n2-1]; for(int i=1;i<n2;i++)ph[i]=v[i-1];
  for(int i=0;i<n2;i++){ fp[i]=Ac[i]*(1-p[i])-Fc[i]*(p[i]*exp(ph[i])-1)+Bc[i]*(exp(u[i])-1); fv[i]=rc[i]*(p[i]*exp(ph[i]-v[i])-1); fu[i]=ec[i]*(exp(v[i]-u[i])-1); } }
// solve Y = R + g f(Y) by Newton; Y holds the initial guess
static int stage(const V&R,double g,V&Y,double tol){
  static V a,b,ph,rp,rv,ru; a.resize(n2);b.resize(n2);ph.resize(n2);rp.resize(n2);rv.resize(n2);ru.resize(n2);
  double*p=&Y[0],*v=&Y[n2],*u=&Y[2*n2]; const double*Rp=&R[0],*Rv=&R[n2],*Ru=&R[2*n2];
  static V dv; dv.resize(n2);
  double last=1e300; const double fn=FL>=0?FL:1e-6;
  for(int it=0;it<12;it++){
    ph[0]=v[n2-1]; for(int i=1;i<n2;i++)ph[i]=v[i-1];
    static V fi,Eu,K,G; for(V*q:{&fi,&Eu,&K,&G})q->resize(n2);
    for(int i=0;i<n2;i++){
      fi[i]=exp(ph[i]); Eu[i]=exp(u[i]); double iv=exp(ph[i]-v[i]); K[i]=p[i]*iv; G[i]=exp(v[i]-u[i]);
      double c=1/(1+g*ec[i]*G[i]);
      double qp=Rp[i]+g*(Ac[i]*(1-p[i])-Fc[i]*(p[i]*fi[i]-1)+Bc[i]*(Eu[i]-1))-p[i];
      double qv=Rv[i]+g*rc[i]*(K[i]-1)-v[i], qu=Ru[i]+g*ec[i]*(G[i]-1)-u[i];
      rp[i]=qp;rv[i]=qv;ru[i]=qu;
      double D=1/(1+g*(Ac[i]+Fc[i]*fi[i]));
      double k=g*rc[i]*iv*D, m=1/(1+g*rc[i]*K[i]-k*g*Bc[i]*Eu[i]*c*g*ec[i]*G[i]);
      a[i]=m*(qv+k*(qp+g*Bc[i]*Eu[i]*c*qu)); b[i]=m*(g*rc[i]*K[i]-k*g*Fc[i]*p[i]*fi[i]);
    }
    double s=0,t=1; for(int i=0;i<n2;i++){ s=a[i]+b[i]*s; t*=b[i]; }
    double x=s/(1-t); for(int i=0;i<n2;i++){ x=a[i]+b[i]*x; dv[i]=x; }
    double e=0;
    for(int i=0;i<n2;i++){ double dph=i?dv[i-1]:dv[n2-1];
      double c=1/(1+g*ec[i]*G[i]), du=c*(ru[i]+g*ec[i]*G[i]*dv[i]);
      double dp=(rp[i]-g*Fc[i]*p[i]*fi[i]*dph+g*Bc[i]*Eu[i]*du)/(1+g*(Ac[i]+Fc[i]*fi[i]));
      p[i]+=dp;v[i]+=dv[i];u[i]+=du;
      double q=max(fabs(dp)/(1e-3+fabs(p[i])),max(fabs(dv[i]),fabs(du))); if(!(q<=e))e=q; }
    if(!(e<1e6))return 0;
    if(e<tol||(e<1e-9&&e>0.3*last))return 1;
    last=e;
  } return 0; }
static const double a_[5][5]={{.25},{.5,.25},{17./50,-1./25,.25},{371./1360,-137./2720,15./544,.25},{25./24,-49./48,125./16,-85./12,.25}};
static const double er[5]={-3./16,-27./32,25./32,0,.25};
int main(int c,char**w){
  FILE*f=fopen(w[1],"r"); int n; if(fscanf(f,"%d",&n)!=1)return 1; for(auto&q:P)for(double&x:q)if(fscanf(f,"%lf",&x)!=1)return 1; fclose(f);
  n2=2*n; for(V*q:{&Ac,&Fc,&Bc,&rc,&ec})q->resize(n2);
  for(int i=0;i<n2;i++){Ac[i]=P[i&1][0];Fc[i]=P[i&1][1];Bc[i]=P[i&1][2];rc[i]=P[i&1][3];ec[i]=P[i&1][4];}
  if(getenv("FLOOR"))FL=atof(getenv("FLOOR"));
  int d=3*n2; V y(d); f=fopen(w[2],"r"); for(int i=0;i<n2;i++)for(int k=0;k<3;k++)if(fscanf(f,"%lf",&y[k*n2+i])!=1)return 1; fclose(f); for(int i=n2;i<d;i++)y[i]=log(y[i]);
  double T=atof(w[3]),sp=atof(w[4]),tol=atof(w[5]),oe=atof(w[6]); const char*fin=c>7?w[7]:0;
  FILE*pf=c>8?fopen(w[8],"w"):0; double dp=c>9?atof(w[9]):0,tp=c>10?atof(w[10]):0,np=tp;
  double t=0,h=sp>0?1/sp:1e-60,nx=0,mn=0; long ns=0,rej=0; V k[5],Y(d),R(d),y0; for(auto&q:k)q.resize(d);
  auto pr=[&](){ double a[4]={1e300,0,1e300,0},dist=0; for(int i=0;i<n2;i++){int s=2*(i&1);a[s]=min(a[s],exp(y[n2+i]));a[s+1]=max(a[s+1],exp(y[n2+i]));}
    for(int i=0;i<d;i++)dist=max(dist,fabs((i<n2?y[i]:exp(y[i]))-1)); printf("%.6f  %.6g %.10f  %.6g %.10f  %.3e  %.3e %ld\n",t,a[0],a[1],a[2],a[3],dist,mn,ns); fflush(stdout); };
  FILE*sn=0; if(fin&&getenv("SNAP")){sn=fopen((string(fin)+".snap").c_str(),"wb");}
  printf("# t  vM_min vM_max  vC_min vC_max  max|q-1|  smallest log v, log u so far, steps\n");
  while(true){
    if(t>=nx-1e-12){pr();nx+=oe; if(sn){fwrite(&t,8,1,sn);fwrite(&y[0],8,d,sn);fflush(sn);}} if(t>=T-1e-12)break;
    if(pf&&t>=np-1e-12){fprintf(pf,"%.12f",t);for(int j=0;j<6;j++)fprintf(pf," %.12e",y[(j%3)*n2+j/3]);fprintf(pf,"\n");np+=dp;}
    double hh=h; if(sp<=0){double lim=min(nx,T)-t; if(pf)lim=min(lim,max(np-t,1e-9)); if(hh>lim)hh=lim;}
    bool ok=true; Y=y;
    for(int s=0;s<5&&ok;s++){ R=y; for(int q=0;q<s;q++){double z=hh*a_[s][q]; for(int i=0;i<d;i++)R[i]+=z*k[q][i];}
      ok=stage(R,hh*.25,Y,1e-7); double z=4/hh; for(int i=0;i<d;i++)k[s][i]=(Y[i]-R[i])*z; }
    if(sp>0){ if(!ok){printf("Newton failed at t=%g\n",t);return 2;} }
    else { double e=ok?0:1e9; if(ok){ for(int i=0;i<d;i++){double z=0;for(int s=0;s<5;s++)z+=er[s]*k[s][i]; e=max(e,fabs(hh*z)/(i<n2?tol*(1e-3+max(fabs(y[i]),fabs(Y[i]))):tol));} }
      double fac=min(4.,max(.1,.85*pow(max(e,1e-10),-.25))); if(e>1){h=hh*min(fac,.7);rej++; if(h<1e-90){printf("h too small\n");return 3;} continue;} if(hh==h||fac<1)h=hh*fac; }
    t+=hh;ns++;y=Y; if(sp>0)t=ns/sp; for(int i=n2;i<d;i++)mn=min(mn,y[i]);
  }
  if(fin){f=fopen(fin,"w");for(int i=0;i<n2;i++){for(int q=0;q<3;q++)fprintf(f,"%.17g ",q?exp(y[q*n2+i]):y[i]);fprintf(f,"\n");}fclose(f);}
  printf("# steps %ld rejected %ld\n",ns,rej);
}
