#include <stdio.h>
#include <stdlib.h>
#include <math.h>
// S=1-int_{t-r}^t J, F=k int_{t-1}^t J, trapezoid with step h=1/N
int main(int c,char**v){double r=atof(v[1]),k=atof(v[2]),a=atof(v[3]);int N=400;int T=3000;double h=1./N;int R=(int)(r*N);double fr=r*N-R;long n=(long)T*N,o=R+2;
double*J=malloc((n+o+2)*8),*P=malloc((n+o+2)*8);double Js=(1-1/k)/r;
for(long i=0;i<=o;i++)J[i]=Js*(1+a*sin(i*h*1.9));P[0]=0;for(long i=1;i<=o;i++)P[i]=P[i-1]+h*(J[i]+J[i-1])/2;
double mx=0,mn=9;for(long i=o+1;i<n+o;i++){double g=J[i-1];for(int q=0;q<4;q++){double Pi=P[i-1]+h*(J[i-1]+g)/2;double L=P[i-R]*(1-fr)+P[i-R-1]*fr;double S=1-(Pi-L),F=k*(Pi-P[i-N]);g=S*F;if(q==3){P[i]=Pi;if(F>mx)mx=F;if(F<mn)mn=F;}}J[i]=g;
 if((i-o)%(T*N/6)==0){printf("  t=%ld F %.4f..%.4f\n",(i-o)/N,mn,mx);mx=0;mn=9;}}}
