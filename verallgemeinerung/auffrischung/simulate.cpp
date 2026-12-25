// Direct simulation of the full (nonlinear) model, no linearisation and no assumption about periods.
// Follows cohorts by the clock a = time since last recovery or vaccination.
// stdin, one run per line: name R0 T cx infectious M cv h years y0 prot0 imp grad
//   grad = 0 all-or-nothing protection, 1 gradual loss (susceptibility 1 - P(a) for everybody)
//   y0 = infected at t = 0, prot0 = share whose clock is spread evenly over [0, M or T], rest starts at clock 0..h
//   imp = new infections per person and day from outside
// output: name mean max min (over the last third) doses/person/year, max of second-to-last sixth, last sixth, period
#include <cmath>
#include <cstdio>
#include <vector>
#include <string>
#include <iostream>
#include <algorithm>
using namespace std;
// upper regularised incomplete gamma Q(k,x)
static double gq(double k,double x){
  if(x<=0) return 1; double gl=lgamma(k);
  if(x<k+1){double s=1/k,t=s;for(int n=1;n<100000;n++){t*=x/(k+n);s+=t;if(t<s*1e-16)break;}return 1-s*exp(-x+k*log(x)-gl);}
  double b=x+1-k,c=1e300,d=1/b,h=d;for(int i=1;i<100000;i++){double an=-i*(i-k);b+=2;d=an*d+b;if(fabs(d)<1e-300)d=1e-300;c=b+an/c;if(fabs(c)<1e-300)c=1e-300;d=1/d;double e=d*c;h*=e;if(fabs(e-1)<1e-15)break;}
  return exp(-x+k*log(x)-gl)*h;}
int main(){
  string name; double R0,T,cx,DI,M,cv,h,years,y0,prot0,imp; int grad; 
  while(cin>>name>>R0>>T>>cx>>DI>>M>>cv>>h>>years>>y0>>prot0>>imp>>grad){
    bool vac=M>0; double kx=1/(cx*cx),kv=1/(cv*cv),g=1/DI,beta=R0*g;
    vector<double> P,G; 
    for(int j=0;;j++){double a=j*h;double p=gq(kx,a*kx/T),q=vac?gq(kv,a*kv/M):1.0; P.push_back(p);G.push_back(q);
      if((vac?q:p)<1e-11||j>400000)break;}
    int n=P.size(); double z_old=0;            // z_old: susceptible, clock beyond the table (never vaccinated case)
    // ring buffers: b = cohort size at clock 0, z = susceptible part divided by G
    vector<double> b(n,0),z(n,0); int head=0;
    // start: share prot0 with clocks spread evenly over [0,W], rest clock 0
    double W=vac?M:T; int m=min(n-1,(int)(W/h)); double rest=1-y0;
    { double s=0; for(int j=0;j<m;j++) s+=1; for(int j=0;j<m;j++){double c=prot0*rest/s; b[j]=c/G[j]; z[j]=grad?b[j]:b[j]*(1-P[j]);}
      b[0]+=(1-prot0)*rest; z[0]=grad?b[0]:b[0]*(1-P[0]); }
    double y=y0,S=0; for(int j=0;j<n;j++) S+=G[j]*z[j]*(grad?1-P[j]:1);
    long steps=(long)(years*365/h); long per=(long)max(1.0,1/h); vector<double> ys; ys.reserve(steps/per+2); double dose=0,doseT=0;
    double Fprev=beta*y;
    for(long t=0;t<steps;t++){
      double yh=y*exp((beta*S-g)*h/2); double F=beta*yh, e=exp(-F*h), eh=exp(-F*h/2), ei=exp(-imp*h);
      e*=ei; eh*=sqrt(ei);
      double inf=0,vacc=0,Sn=0, q=-expm1(-(F+imp)*h), qh=-expm1(-(F+imp)*h/2);   // 1-e, 1-eh without cancellation when F is tiny
      // clock j -> j+1; two straight pieces of the ring buffer
      double carry=0;
      for(int part=0;part<2;part++){
        int j0=part?n-head:0, j1=part?n-1:min(n-1,n-head); double*zp=&z[0]+(part?-(n-head):head),*bp=&b[0]+(part?-(n-head):head);
        if(grad) for(int j=j0;j<j1;j++){ double zz=zp[j],sg=1-0.5*(P[j]+P[j+1]),x=(F+imp)*sg*h,lost=-zz*expm1(-x),zn=zz-lost,gm=0.5*(G[j]+G[j+1]);
          inf+=lost*gm; vacc+=(G[j]-G[j+1])*0.5*(zz+zn); zp[j]=zn; Sn+=G[j+1]*zn*(1-P[j+1]);}
        else for(int j=j0;j<j1;j++){ double zz=zp[j],d=bp[j]*(P[j]-P[j+1]);
          double zn=zz*e+d*eh, gm=0.5*(G[j]+G[j+1]);
          inf+=(zz*q+d*qh)*gm; vacc+=(G[j]-G[j+1])*0.5*(zz+zn+bp[j]*(P[j]+P[j+1])); zp[j]=zn; Sn+=G[j+1]*zn;}}
      {int i=head+n-1; if(i>=n)i-=n; carry=G[n-1]*(z[i]+(grad?0:b[i]*P[n-1]));}
      if(vac) vacc+=carry; else { inf+=z_old*q; z_old=z_old*e+carry; Sn+=z_old; }
      double rec=g*h*yh; double yn=y+inf-rec; if(yn<0)yn=1e-300;
      head=(head-1+n)%n; b[head]=rec+vacc; z[head]=grad?b[head]:0; S=Sn; y=yn;
      if(t%per==0) ys.push_back(y);
      if(t>=steps*2/3){dose+=vacc;doseT+=h;}
    }
    size_t N=ys.size(),a=N*2/3,c=N*5/6; double mean=0,mx=0,mn=1; for(size_t i=a;i<N;i++){mean+=ys[i];mx=max(mx,ys[i]);mn=min(mn,ys[i]);} mean/=N-a;
    double m1=*max_element(ys.begin()+a,ys.begin()+c),m2=*max_element(ys.begin()+c,ys.end());
    // period: mean distance of upward crossings of the mean
    vector<double> cr; for(size_t i=a+1;i<N;i++) if(ys[i-1]<mean&&ys[i]>=mean) cr.push_back(i);
    double period=cr.size()>2?(cr.back()-cr.front())/(cr.size()-1):0;
    printf("%s %.8g %.8g %.4g %.5f %.8g %.8g %.1f\n",name.c_str(),mean,mx,mn,dose/doseT*365,m1,m2,period); fflush(stdout);
    if(getenv("TRACE")){FILE*f=fopen((string(getenv("TRACE"))+"/"+name+".txt").c_str(),"w");size_t L=min<size_t>(N,(size_t)365*40);for(size_t i=N-L;i<N;i++)fprintf(f,"%.6g\n",ys[i]);fclose(f);}
  }}
