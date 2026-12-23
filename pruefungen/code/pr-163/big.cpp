// Large disturbances when (B) holds: natural protection 1 or 2 stages, vaccine protection M stages, random p, R0, outbreak start.  RK4 in log i.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <algorithm>
using V=std::vector<double>;
int main(int c,char**a){std::mt19937 g(atoi(a[1]));int N=atoi(a[2]);auto U=[&](double l,double h){return l+(h-l)*std::uniform_real_distribution<>()(g);};int wave=0,done=0,slow=0;
 for(int k=0;k<N;k++){int m=1+(g()%2),M=5+g()%36;double T=pow(10,U(0,2)),Tv=pow(10,U(.5,2.2)),pT=pow(10,U(-1,1)),p=pT/Tv,F=pow(10,U(-1.7,.7)),R0=1+pT+F*(1+T),is=F/R0;
  double q=m/T,r=M/Tv,h=std::min(std::min(.4/(R0+p+1),.4/r),.4/q);h=std::min(h,.05);int n=1+m+M;V u(n,0.),k1(n),k2(n),k3(n),k4(n),w(n);u[0]=log(1e-4);
  auto f=[&](const V&x,V&d){double i=exp(x[0]),s=1-i;for(int j=1;j<n;j++)s-=x[j];d[0]=R0*s-1;d[1]=i-q*x[1];if(m==2)d[2]=q*(x[1]-x[2]);int b=1+m;d[b]=p*s-r*x[b];for(int j=b+1;j<n;j++)d[j]=r*(x[j-1]-x[j]);};
  double te=60*(T+Tv)+600;long S=te/h;double A[3]={0,0,0};for(int part=0;part<4;part++){double lo=1e9,hi=-1e9;for(long s=0;s<S/4;s++){f(u,k1);for(int j=0;j<n;j++)w[j]=u[j]+h/2*k1[j];f(w,k2);for(int j=0;j<n;j++)w[j]=u[j]+h/2*k2[j];f(w,k3);for(int j=0;j<n;j++)w[j]=u[j]+h*k3[j];f(w,k4);for(int j=0;j<n;j++)u[j]+=h/6*(k1[j]+2*k2[j]+2*k3[j]+k4[j]);lo=std::min(lo,u[0]);hi=std::max(hi,u[0]);}if(part)A[part-1]=hi-lo;}
  if(!(std::isfinite(u[0])))continue;done++;if(A[2]>1e-3){slow++;if(A[2]>.9*A[1]){wave++;printf("  wave? m=%d M=%d T=%g Tv=%g p=%g R0=%g amp %g %g\n",m,M,T,Tv,p,R0,A[1],A[2]);}}}
 printf("seed %s: %d runs, not yet settled %d, persistent %d\n",a[1],done,slow,wave);}
