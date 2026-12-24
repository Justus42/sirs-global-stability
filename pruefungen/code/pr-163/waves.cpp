// Reviewer's own search for sustained waves in the stage model (RK4, fixed step, state log i, r_1..r_K).
// Modes:  starts R0 T K p n seed          many random starts, one parameter set
//         kscan / rscan                   how close is the example R0=3, T=52, K=16 to parameters WITH waves at p=0?
//         follow R0a R0b steps T K p      follow a wave while R0 changes from R0a to R0b in small steps
//         ramp                            waves at p=1/43, vaccination lowered; and stopped at 400 phases
//         efforts                         the 12 grid cases: highest lasting peak for every vaccination effort
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using V=std::vector<double>;
struct Res{int kind;double peak,trough,mean;V u;};           // kind 0 calm, 1 waves, 2 undecided
static double istar(double R0,double T,double p){return (1-(1+p*T)/R0)/(1+T);}
static inline void f(const double*x,double*d,int K,double R0,double q,double p){double i=exp(x[0]),s=1-i;for(int j=1;j<=K;j++)s-=x[j];
 d[0]=R0*s-1;d[1]=i+p*s-q*x[1];for(int j=2;j<=K;j++)d[j]=q*(x[j-1]-x[j]);}
static void step(V&u,int K,double R0,double q,double p,double h){static thread_local double a[256],b[256],c[256],d[256],w[256];int n=K+1;
 f(u.data(),a,K,R0,q,p);for(int j=0;j<n;j++)w[j]=u[j]+h/2*a[j];f(w,b,K,R0,q,p);for(int j=0;j<n;j++)w[j]=u[j]+h/2*b[j];f(w,c,K,R0,q,p);
 for(int j=0;j<n;j++)w[j]=u[j]+h*c[j];f(w,d,K,R0,q,p);for(int j=0;j<n;j++)u[j]+=h/6*(a[j]+2*b[j]+2*c[j]+d[j]);}
static Res run(double R0,double T,int K,double p,V u,int maxc=60){double q=K/T,h=.05;long N=40*T/h;double old=-1,om=0;int same=0;Res r{2,0,0,0,u};
 for(int c=0;c<maxc;c++){double mx=-1e300,mn=1e300,sum=0;long m=0;
  for(long k=0;k<N;k++){step(u,K,R0,q,p,h);if(k>=N/2){mx=std::max(mx,u[0]);mn=std::min(mn,u[0]);sum+=exp(u[0]);m++;}}
  double amp=mx-mn;r={2,exp(mx),exp(mn),sum/m,u};if(!(amp<1e9)){printf("NaN\n");exit(1);}
  if(amp<.005){r.kind=0;return r;} same=(old>0&&fabs(amp-old)<3e-4*amp&&fabs(mx-om)<3e-4*amp)?same+1:0;if(same==2){r.kind=1;return r;}old=amp;om=mx;}  // the maximum must repeat too, else steady growth from a tiny start looks like a wave
 return r;}
static V start(int K,std::mt19937_64&g,double R0,double T,double p){std::uniform_real_distribution<double>U(0,1);V u(K+1,0.);int t=g()%5;double m=U(g)*.97;
 double lo[]={-650,-60,-20,-10,-4};double li=lo[g()%5]*U(g)-.05;                            // infected share from 10^-280 to 95 %
 if(t==0){}                                                                               // nobody protected
 else if(t==1){std::gamma_distribution<double>G(pow(10,U(g)*3-1.5),1);double s=0;for(int j=1;j<=K;j++)s+=u[j]=G(g)+1e-300;for(int j=1;j<=K;j++)u[j]*=m/s;}
 else if(t==2)u[1+g()%K]=m;                                                              // all protected in one stage
 else if(t==3){double c=U(g);u[1+g()%K]+=m*c;u[1+g()%K]+=m*(1-c);}                        // two groups
 else{double i=istar(R0,T,p);for(int j=1;j<=K;j++)u[j]=T/K*(i+p/R0);double s=0;for(int j=1;j<=K;j++)s+=u[j];li=std::min(li,log(.99*(1-s)));} // equilibrium immunity, infected share moved
 double s=0;for(int j=1;j<=K;j++)s+=u[j];li=std::min(li,log(.999*(1-s)));u[0]=li;return u;}
struct Sum{int n[3]={0,0,0};double pmin=1e9,pmax=0,tmin=1e9,mmin=1e9,mmax=0;V u;};
static Sum many(double R0,double T,int K,double p,int n,int seed){Sum S;
 #pragma omp parallel for schedule(dynamic)
 for(int a=0;a<n;a++){std::mt19937_64 g(seed*100003ULL+a);Res r=run(R0,T,K,p,start(K,g,R0,T,p));
  #pragma omp critical
  {S.n[r.kind]++;if(r.kind==1){if(r.peak>S.pmax)S.u=r.u;S.pmin=std::min(S.pmin,r.peak);S.pmax=std::max(S.pmax,r.peak);S.tmin=std::min(S.tmin,r.trough);S.mmin=std::min(S.mmin,r.mean);S.mmax=std::max(S.mmax,r.mean);}}}
 return S;}
static void show(double R0,double T,int K,double p,const Sum&S){printf("R0=%g T=%g K=%d p=%.6f i*=%.4f%% | calm %d waves %d undecided %d",R0,T,K,p,100*istar(R0,T,p),S.n[0],S.n[1],S.n[2]);
 if(S.n[1])printf(" | peaks %.4f..%.4f%% lowest trough %.1e%% mean %.4f..%.4f%%",100*S.pmin,100*S.pmax,100*S.tmin,100*S.mmin,100*S.mmax);puts("");fflush(stdout);}
int main(int c,char**a){auto D=[&](int k){return atof(a[k]);};std::string m=a[1];
 if(m=="starts"){double p=D(5);show(D(2),D(3),atoi(a[4]),p,many(D(2),D(3),atoi(a[4]),p,atoi(a[6]),atoi(a[7])));}
 if(m=="kscan")for(int K=14;K<=26;K++)show(3,52,K,0,many(3,52,K,0,400,5));
 if(m=="rscan")for(int k=0;k<=16;k++){double R=2+.1*k;show(R,52,16,0,many(R,52,16,0,400,6));}
 if(m=="follow"){double A=D(2),B=D(3),T=D(5),p=D(7);int n=atoi(a[4]),K=atoi(a[6]);Sum S=many(A,T,K,p,200,7);printf("follow, first: ");show(A,T,K,p,S);V u=S.u;double last=0;
  if(u.size())for(int k=1;k<=n;k++){double R=A+(B-A)*k/n;Res r=run(R,T,K,p,u,200);if(r.kind!=1||k==n){printf("   wave last seen at R0=%.4f, peak %.4f%%; at R0=%.4f kind %d\n",k==n&&r.kind==1?R:A+(B-A)*(k-1)/n,100*(k==n&&r.kind==1?r.peak:last),R,r.kind);if(r.kind!=1)break;}last=r.peak;u=r.u;}}
 if(m=="ramp"){V u(17,0.);u[0]=log(1e-4);Res r=run(3,52,16,1/43.,u);V w=r.u;printf("p=1/43 peak %.4f%% trough %.5f%% mean %.4f%%\n",100*r.peak,100*r.trough,100*r.mean);
  for(int k=99;k>=0;k--){r=run(3,52,16,k/4300.,r.u,300);if(r.kind!=1){printf("lowering p: waves until %.2f/43, kind %d at %.2f/43\n",(k+1)/100.,r.kind,k/100.);break;}if(k%5==0)printf("  %.2f/43 peak %.3f%%\n",k/100.,100*r.peak);}
  V e(17,0.);double i=istar(3,52,0);for(int k=0;k<=100;k+=5){double p=k/4300.;V v(17,52/16.*(istar(3,52,p)+p/3));v[0]=log(istar(3,52,p))+.01;Res x=run(3,52,16,p,v,300);printf("  near equilibrium %.2f/43 kind %d peak %.3f%%\n",k/100.,x.kind,100*x.peak);}
  int cnt[3]={0,0,0};std::vector<V> P;double q=16/52.;for(int k=0;k<400;k++){P.push_back(w);for(int j=0;j<4;j++)step(w,16,3,q,1/43.,65.3/1600);}
  for(auto&v:P)cnt[run(3,52,16,0,v).kind]++;printf("vaccination stopped at 400 phases: calm %d waves %d undecided %d\n",cnt[0],cnt[1],cnt[2]);}
 if(m=="efforts"){double C[12][3]={{52,100,8.2},{52,25,3},{52,11,2},{380,100,3},{380,100,5},{380,100,8.2},{380,25,2},{380,25,3},{380,11,1.28},{380,11,2},{380,6,1.28},{380,4,1.28}};
  for(int j=atoi(a[2]);j<atoi(a[3]);j++){double T=C[j][0],R0=C[j][2];int K=C[j][1];printf("== T=%g K=%d R0=%g\n",T,K,R0);
   for(int e=0;e<=98;e+=(e==0?2:e<90?atoi(a[4]):1)){double p=e/100.*(R0-1)/T;printf("effort %2d%% ",e);show(R0,T,K,p,many(R0,T,K,p,e?16:48,11));}}}
}
