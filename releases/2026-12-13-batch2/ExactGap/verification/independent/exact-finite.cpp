#include <iostream>
#include <cassert>
#include <string>
#include <vector>
#include <array>
#include <algorithm>
#include <map>
using namespace std;
int gamma2(const vector<int> &A, const vector<vector<int>>& masks){
 int n=A.size(),full=(1<<n)-1,forced=0;
 for(int i=0;i<n;i++)if(__builtin_popcount((unsigned)A[i])<2)forced|=1<<i;
 for(int q=__builtin_popcount((unsigned)forced);q<=n;q++)for(int s:masks[q]){
   if((s&forced)!=forced)continue;
   bool ok=true;
   for(int M=full^s;M;M&=M-1){int i=__builtin_ctz((unsigned)M),q=A[i]&s;if(!(q&(q-1))){ok=false;break;}}
   if(ok)return q;
 }
 abort();
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 array<vector<vector<int>>,11> T;
 for(int n=2;n<=10;n++){
   T[n].resize(n+1);
   for(unsigned s=0;s<(1u<<n);s++)T[n][__builtin_popcount(s)].push_back(s);
 }
 string line;array<long long,11> C{};map<pair<int,int>,pair<int,string>> M;array<long long,11> bcyc{};
 long long total=0,d2=0,low=0,high=0,dAll=0,local=0,countd3=0,countd4=0,highds=0,fixedCount=0;
 while(getline(cin,line)){
  if(line.rfind(">>graph6<<",0)==0)line.erase(0,10);
  if(line.empty())continue;
  int n=line[0]-63,full=(1<<n)-1;assert(2<=n&&n<=10);
  vector<int> A(n);int m=0,i=0;
  for(int v=0;v<n;v++)for(int u=0;u<v;u++,i++)if(((line[1+i/6]-63)>>(5-i%6))&1){
    A[v]|=1<<u;A[u]|=1<<v;m++;
  }
  int seen=1,frontier=1;
  for (;frontier;) {int u=__builtin_ctz((unsigned)frontier); frontier&=frontier-1;
    int delta=A[u]&~seen; seen|=delta; frontier|=delta;
  }
  assert(seen==full);
  vector<int> D(n);for(int i=0;i<n;i++)D[i]=__builtin_popcount((unsigned)A[i]);
  sort(D.begin(),D.end());assert(D.front()>0);int a=0,s=0;
  for(int v:D){if(s+v>m)break;s+=v;a++;}
  int c=m+1-n;assert(c>=0&&a<n);
  int g=gamma2(A,T[n]),ell=count(D.begin(),D.end(),1),d=D[a];
  assert(g<=a+1+c/3&&2*g<=m+ell+1);
  assert(18*g<=18*a+n+16);
  if(g>a) {int r=g-a-1; assert(n>=18*r+2 && m>=21*r+1 && c>=3*r);}
  int best=(n+16)/18-(n>=21&&n%18==3);
  assert(g-a<=best);
  for(int r=0;r<=max(0,g-a-1);r++){
     bool achieved=(g>=a+1+r);
     bool permitted=(n>=18*r+2&&(r==0||n!=18*r+3));
     int bump=((r==0&&n==3)||(r>=1&&n==18*r+4));
     if(achieved){
       assert(permitted&&m+1>=n+3*r+bump&&c>=3*r+bump);
       if(c==3*r+bump)assert(g-a==r+1);
       ++fixedCount;
     }
  }
  int p=n-g;
  if(D.back()>=3){
    for(int cap=3;cap<=max(11,D.back()+1);cap++){
      int E=0; for(int degree:D) E+=max(0,degree-cap);
      assert(18*m-18*E-cap*n-18*cap*p<=18-2*cap);
      countd3+=(cap==3);countd4+=(cap==4);highds+=(cap>=9);++local;
    }
  }
  assert(n+2*g<=2*n+2*m-2*n+ell+2);
  ++d2;
  // For caps above maximum degree, the excess vanishes and (n-g)*cap is nondecreasing.
  for(int cap=2;cap<=max(2,D.back());cap++){
    int excess=0;for(int degree:D)excess+=max(0,degree-cap);
    assert(n+cap*g<=cap*n+excess+2);++dAll;
  }
  if(d>=3){assert(d*g+n<=d*(a+1)+m+1);++high;}else{assert(g<=a+1);++low;}
  auto key=make_pair(n,c);auto it=M.find(key);
  if(it==M.end()||it->second.first<g-a)M[key]={g-a,line};
  if(c==2) bcyc[n]++;
  C[n]++;total++;
 }
 assert(C[8]==11117&&C[9]==261080&&C[10]==11716571);
 cout<<"Exact graph families checked n=8,9,10: "<<C[8]<<" "<<C[9]<<" "<<C[10]<<", total "<<total<<'\n';
 cout<<"Every graph verified connected; relevant exact cap/graph pairs: "<<dAll<<endl;
 cout<<"Fixed-order profile graph/achieved-gap pairs: "<<fixedCount<<endl;
 cout<<"Order bound and three minima checked per graph; local-cap cases "<<local
     <<" (d=3: "<<countd3<<", d=4: "<<countd4<<", d>=9: "<<highds<<")"<<endl;
 cout<<"Cutoffs <=2 and >=3: "<<low<<" "<<high<<"; d=2 check "<<d2<<'\n';
 for(int n=8;n<=10;n++){
   auto [best,example]=M[{n,2}];
   cout<<"bicyclic n="<<n<<" count "<<bcyc[n]<<" max gap "<<best<<" witness "<<example<<'\n';
   for(int c=0;c<7;c++){
     auto [best,example]=M[{n,c}];
     cout<<"n="<<n<<", c="<<c<<", max gap "<<best<<" witness "<<example<<'\n';
   }
 }
 cout<<"PASS\n";
}
