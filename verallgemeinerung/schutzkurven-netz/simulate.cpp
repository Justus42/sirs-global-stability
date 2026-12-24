// Independent check: original model with delays, no periodicity assumed, no Fourier.
//  y_i' = x_i sum_j W_ij y_j - g_i y_i ,   x_i' = - x_i sum_j W_ij y_j + g_i sum_k p_ik y_i(t - tau_ik)
// RK4, history by cubic Hermite interpolation.  Input (stdin): n, W, g, per city: number of atoms, (tau,p)..., x0,y0 (constant history y=yh_i before t=0 consistent with x+y+R=1),
// amplitude of the start: y history multiplied by (1+amp*cos(freq*t+phase_i)); then x(0)=1-y-R.   T, dt, output step
#include <cstdio>
#include <vector>
#include <cmath>
#include <algorithm>
using namespace std; typedef double D; typedef vector<D> V;
int main(){ int n; if(scanf("%d",&n)!=1) return 1; vector<V> W(n,V(n)),tau(n),p(n); V g(n),yh(n),ph(n),am(n);
 for(auto&r:W)for(auto&x:r)scanf("%lf",&x); for(auto&x:g)scanf("%lf",&x);
 for(int i=0;i<n;i++){int k;scanf("%d",&k);tau[i].resize(k);p[i].resize(k);for(int j=0;j<k;j++)scanf("%lf %lf",&tau[i][j],&p[i][j]);}
 for(int i=0;i<n;i++)scanf("%lf %lf %lf",&yh[i],&am[i],&ph[i]); D fr,T,dt,out; scanf("%lf %lf %lf %lf",&fr,&T,&dt,&out);
 auto h0=[&](int i,D t){return yh[i]*(1+am[i]*cos(fr*t+ph[i]));};
 long M=lround(T/dt); vector<V> Y(n,V(M+1)),dY(n,V(M+1)); V x(n),y(n);
 for(int i=0;i<n;i++){ y[i]=h0(i,0); D R=0; // R(0)=g sum p int_{-tau}^0 y
   for(size_t j=0;j<tau[i].size();j++){D a=-tau[i][j]; auto F=[&](D t){return yh[i]*(t+am[i]/fr*sin(fr*t+ph[i]));}; R+=g[i]*p[i][j]*(F(0)-F(a));}
   x[i]=1-y[i]-R; if(x[i]<=0){printf("bad start %d %g\n",i,x[i]);return 1;} }
 long cur=0; auto hist=[&](int i,D t)->D{ if(t<=0) return h0(i,t); long k=(long)floor(t/dt+1e-9); D u=t/dt-k; if(u<1e-7) return Y[i][min(k,cur)]; if(k>=cur) {k=cur-1;u=t/dt-k;}
   D a=Y[i][k],b=Y[i][k+1],c=dY[i][k]*dt,d=dY[i][k+1]*dt; return a+u*(c+u*(3*(b-a)-2*c-d+u*(2*(a-b)+c+d))); };
 auto rhs=[&](D t,const V&x,const V&y,V&dx,V&dy){ for(int i=0;i<n;i++){D f=0;for(int j=0;j<n;j++)f+=W[i][j]*y[j]; D in=0; for(size_t j=0;j<tau[i].size();j++) in+=p[i][j]*(tau[i][j]<1e-12?y[i]:hist(i,t-tau[i][j])); dy[i]=x[i]*f-g[i]*y[i]; dx[i]=-x[i]*f+g[i]*in;} };
 V a1(n),b1(n),a2(n),b2(n),a3(n),b3(n),a4(n),b4(n),xx(n),yy(n); D nextw=0,t=0; V mn(n,1e9),mx(n,0);
 for(long s=0;s<=M;s++){ t=s*dt; cur=s; for(int i=0;i<n;i++)Y[i][s]=y[i]; rhs(t,x,y,a1,b1); for(int i=0;i<n;i++){dY[i][s]=b1[i];mn[i]=min(mn[i],y[i]);mx[i]=max(mx[i],y[i]);}
  if(t>=nextw-1e-9){ printf("%.6f",t); for(int i=0;i<n;i++)printf(" %.12g %.12g %.12g",x[i],mn[i],mx[i]); printf("\n"); nextw+=out; fill(mn.begin(),mn.end(),1e9);fill(mx.begin(),mx.end(),0);} if(s==M)break;
  for(int i=0;i<n;i++){xx[i]=x[i]+dt/2*a1[i];yy[i]=y[i]+dt/2*b1[i];} rhs(t+dt/2,xx,yy,a2,b2);
  for(int i=0;i<n;i++){xx[i]=x[i]+dt/2*a2[i];yy[i]=y[i]+dt/2*b2[i];} rhs(t+dt/2,xx,yy,a3,b3);
  for(int i=0;i<n;i++){xx[i]=x[i]+dt*a3[i];yy[i]=y[i]+dt*b3[i];} rhs(t+dt,xx,yy,a4,b4);
  for(int i=0;i<n;i++){x[i]+=dt/6*(a1[i]+2*a2[i]+2*a3[i]+a4[i]);y[i]+=dt/6*(b1[i]+2*b2[i]+2*b3[i]+b4[i]);} }
}
