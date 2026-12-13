// g++ -std=c++17 -Wall -Wextra -O3 gapcheck.cpp -o gapcheck
// Input connected graph6, n = 3,...,10. Supplement: see alternative commented sampler.
#include<bits/stdc++.h>
using namespace std; using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int low(U x){return __builtin_ctz(x);}
struct Report {
  int ngraphs=0,bal=1000,fgap=1000,cut=1000,best=-1000;
  string worst, bestid;
};
Report rep[15];
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 string s;
 while(cin>>s){
   int n=s[0]-63;assert(n>=3&&n<=15);
   auto&r=rep[n];++r.ngraphs;
   U a[16]={},m=0,b=0;int d[16]={},tot[16]={};
   for(int i=1,k=0;i<n;i++) for(int j=0;j<i;j++,k++)
    if((s[k/6+1]-63)&(1<<(5-k%6))){a[i]|=1u<<j;a[j]|=1u<<i;m++;}
   for(int i=0;i<n;i++){d[i]=pc(a[i]);tot[d[i]]++;if(d[i]>1)b|=1u<<i;}
   int ca=0,k=0,cut=0;
   for(int i=1;i<=n;i++)for(int q=0;q<tot[i];q++){
      ca+=i;
      if(ca<=int(m))k++;else if(!cut)cut=i;
   }
   int q=0;
   for(U x=b;x;x=(x-1)&b){
      if(pc(x)<=q)continue;
      bool ok=true;
      for(U y=x;y;y&=y-1){
        int i=low(y);
        if(pc(a[i]&~x)<2){ok=false;break;}
      }
      if(ok)q=pc(x);
   }
   int h=pc(b)-tot[2], gap=n-q-k, c=m+1-n;
   int bal=4*q-2*h-tot[2];
   if(bal<r.bal){r.bal=bal;r.worst=s;}
   if(gap>r.best){r.best=gap;r.bestid=s;}
   r.fgap=min(r.fgap,n+16-18*gap);
   r.cut=min(r.cut,c-cut*(gap-1));
   assert(gap<=c/3+1&&2*(n-q)<=int(m)+1+tot[1]);
   for(int j=2;j<=n;j++){
     int excess=0;for(int i=0;i<n;i++)excess+=max(0,d[i]-j);
     assert(n<=2+q*j+excess);
   }
 }
 cout<<"n graphs min(4q-2h-t) witness min(n+16-18gap) min(c-cut*(gap-1)) maxgap example\n";
 for(int n=3;n<=14;n++){auto&r=rep[n];if(r.ngraphs)cout<<n<<" "<<r.ngraphs<<" "<<r.bal<<" "<<r.worst<<" "<<r.fgap<<" "<<r.cut<<" "<<r.best<<" "<<r.bestid<<"\n";}
}
