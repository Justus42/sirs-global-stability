// Search for starts that contradict "every start with infection oscillates / reaches Gamma". Plain doubles, a hint only.
// stdin: c[6] L[36] nq (r a b k)*nq gamma[5] T h n (y[6])*n ; output per start: distance to Gamma, amplitude, min I3, periods*
#include <cstdio>
#include <vector>
#include <cmath>
#include <thread>
#include <atomic>
double c[6],L[36],g[5],T,h;int nq,n;struct Q{int r,a,b;double k;};std::vector<Q> q;
static void f(const double*y,double*d){for(int i=0;i<6;i++){d[i]=c[i];for(int j=0;j<6;j++)d[i]+=L[6*i+j]*y[j];}for(auto&t:q)d[t.r]+=t.k*y[t.a]*y[t.b];}
static void rk(const double*y,double h,double*z){double a[6],b[6],e[6],d[6],t[6];f(y,a);for(int i=0;i<6;i++)t[i]=y[i]+h/2*a[i];f(t,b);for(int i=0;i<6;i++)t[i]=y[i]+h/2*b[i];f(t,e);for(int i=0;i<6;i++)t[i]=y[i]+h*e[i];f(t,d);for(int i=0;i<6;i++)z[i]=y[i]+h/6*(a[i]+2*b[i]+2*e[i]+d[i]);}
int main(){auto R=[]{double x;if(scanf("%lf",&x)!=1)x=0;return x;};for(double&x:c)x=R();for(double&x:L)x=R();nq=R();for(int i=0;i<nq;i++){Q t;t.r=R();t.a=R();t.b=R();t.k=R();q.push_back(t);}for(double&x:g)x=R();T=R();h=R();n=R();
 std::vector<double> Y(6*n),O(3*n);for(double&x:Y)x=R();std::atomic<int> k(0);std::vector<std::thread> v;
 for(int t=0;t<4;t++)v.emplace_back([&]{for(int i;(i=k++)<n;){double*y=&Y[6*i],z[6],p[6]={0},lo=1e9,hi=0;long N=T/h;for(long s=0;s<N;s++){rk(y,h,z);if(y[5]<1&&z[5]>=1){double a=0,b=h;for(int m=0;m<45;m++){double w=(a+b)/2;rk(y,w,p);(p[5]<1?a:b)=w;}}for(int j=0;j<6;j++)y[j]=z[j];if(s*h>T-2){lo=std::fmin(lo,y[5]);hi=std::fmax(hi,y[5]);}}
  double d=0;for(int j=0;j<5;j++)d=std::fmax(d,std::fabs(p[j]-g[j]));O[3*i]=d;O[3*i+1]=hi-lo;O[3*i+2]=lo;}});for(auto&t:v)t.join();
 for(int i=0;i<n;i++)printf("%.6e %.6e %.6e\n",O[3*i],O[3*i+1],O[3*i+2]);}
