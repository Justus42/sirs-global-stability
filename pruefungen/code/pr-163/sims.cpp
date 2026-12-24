// Own fixed-step RK4 for the stage model in log i (reviewer).  args: R0 G m p i0 mode tend  (mode 0: near equilibrium, 1: i=i0, rest susceptible)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
using V=std::vector<double>;
int main(int c,char**a){double R0=atof(a[1]),G=atof(a[2]);int m=atoi(a[3]);double p=atof(a[4]),i0=atof(a[5]);int mode=atoi(a[6]);double te=atof(a[7]);
 double q=m/G,h=std::min(0.02,0.5/q);int n=m+1;double is=(1-1/R0-p*G/R0)/(1+G);V u(n),k1(n),k2(n),k3(n),k4(n),w(n);
 u[0]=log(mode?i0:is*i0);for(int j=1;j<n;j++)u[j]=mode?0:(is+p/R0)/q;
 auto f=[&](const V&x,V&d){double i=exp(x[0]),s=1-i;for(int j=1;j<n;j++)s-=x[j];d[0]=R0*s-1;d[1]=i+p*s-q*x[1];for(int j=2;j<n;j++)d[j]=q*(x[j-1]-x[j]);};
 long N=te/h;double sum=0,mx=0,mn=1,mx0=0,mn0=1,first=-1,lastp=-1;int np=0;double y1=0,y2=0;long cnt=0;
 for(long s=0;s<N;s++){f(u,k1);for(int j=0;j<n;j++)w[j]=u[j]+h/2*k1[j];f(w,k2);for(int j=0;j<n;j++)w[j]=u[j]+h/2*k2[j];f(w,k3);for(int j=0;j<n;j++)w[j]=u[j]+h*k3[j];f(w,k4);
  for(int j=0;j<n;j++)u[j]+=h/6*(k1[j]+2*k2[j]+2*k3[j]+k4[j]);double y=exp(u[0]);
  if(s>N/2&&s<=3*N/4){mx0=std::max(mx0,y);mn0=std::min(mn0,y);} if(s>3*N/4){if(y1>y2&&y1>=y){if(first<0)first=s;else np++;lastp=s;}mx=std::max(mx,y);mn=std::min(mn,y);sum+=y;cnt++;}
  y2=y1;y1=y;}
 printf("R0=%g G=%g m=%d p=%.6g start %s %g | i*=%.4f%% mean %.4f%% peak %.4f%% trough %.6f%% (window before %.4f / %.6f) period %.2f\n",R0,G,m,p,mode?"outbreak":"near",i0,100*is,100*sum/cnt,100*mx,100*mn,100*mx0,100*mn0,np?(lastp-first)*h/np:NAN);}
