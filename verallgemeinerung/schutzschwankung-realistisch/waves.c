/* J=S*F. F: output of gamma(a) chain (mean 1) times R0. 1-S: gamma(k) chain (mean T). RK4, linear chain trick.
   args: a k T R0 start tend dt [imported force of infection] ; start 0: nearly all susceptible, 1e-6 infected; 1: large synchronous wave; 2: equilibrium +1%
   prints relative amplitude (max-min)/mean of J in windows of length 4T at tend/2 and at tend, and the smallest J/mean in the last */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int a,k; static double T,R0,imp=0;
static double rhs(const double*x,double*d){ double R=0; for(int i=0;i<k;i++)R+=x[a+i]; double S=1-R, F=R0*x[a-1]*a+imp, J=S*F; /* x[0..a-1]: chain of infectivity */
  d[0]=J-a*x[0]; for(int i=1;i<a;i++)d[i]=a*(x[i-1]-x[i]); double r=k/T; d[a]=J-r*x[a]; for(int i=1;i<k;i++)d[a+i]=r*(x[a+i-1]-x[a+i]); return J; }
int main(int c,char**v){ a=atoi(v[1]);k=atoi(v[2]);T=atof(v[3]);R0=atof(v[4]);int st=atoi(v[5]);double te=atof(v[6]),dt=atof(v[7]);if(c>8)imp=atof(v[8]); int n=a+k;
  double*x=calloc(n*6,8),*k1=x+n,*k2=x+2*n,*k3=x+3*n,*k4=x+4*n,*y=x+5*n; double Js=(1-1/R0)/T;
  for(int i=0;i<a;i++)x[i]=st==0?1e-6:st==1?0.05/a:Js/a*1.01; for(int i=0;i<k;i++)x[a+i]=st==0?0:st==1?(i<k/4+1?0.9/(k/4+1):0):Js*T/k;
  long N=te/dt; double mx[2]={0,0},mn[2]={1e9,1e9},s[2]={0,0};long m[2]={0,0}; double W=4*T;
  for(long q=0;q<N;q++){ double t=q*dt,J=rhs(x,k1); int b=(t>te/2-W&&t<te/2)?0:(t>te-W)?1:-1; if(b>=0){ if(J>mx[b])mx[b]=J; if(J<mn[b])mn[b]=J; s[b]+=J;m[b]++; }
    for(int i=0;i<n;i++)y[i]=x[i]+dt/2*k1[i]; rhs(y,k2); for(int i=0;i<n;i++)y[i]=x[i]+dt/2*k2[i]; rhs(y,k3); for(int i=0;i<n;i++)y[i]=x[i]+dt*k3[i]; rhs(y,k4);
    for(int i=0;i<n;i++)x[i]+=dt/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]); }
  printf("%d %d %g %g %d %.5f %.5f %.3g\n",a,k,T,R0,st,(mx[0]-mn[0])/(s[0]/m[0]),(mx[1]-mn[1])/(s[1]/m[1]),mn[1]/(s[1]/m[1])); }
