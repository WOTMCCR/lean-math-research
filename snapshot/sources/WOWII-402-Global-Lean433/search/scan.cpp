#include <bits/stdc++.h>
using namespace std;
using U = unsigned;
inline int bc(U x) {return __builtin_popcount(x);}
inline int first(U x) {return __builtin_ctz(x);}
constexpr int S=17;
int n;
U N[S],V;
vector<U> sets[S][S+1];
U findTD(int d) {
 for(U D:sets[n][d]){
  U r=0;
  for(U t=D;t;t&=t-1)r|=N[first(t)];
  if(r==V)return D;
 }
 return 0;
}
U find2(int d) {
 if(d>=n)return V;
 for(U D:sets[n][d]){
  U t=V-D;
  while(t&&bc(N[first(t)]&D)>=2)t&=t-1;
  if(!t)return D;
 }
 return 0;
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 long long total[S]{}, count[S]{},tested[S]{};
 for(n=3;n<S;n++)for(U t=0;t<1U<<n;t++)sets[n][bc(t)].push_back(t);
 string s;
 while(cin>>s){
  n=s[0]-63;assert(3<=n&&n<S);V=(1u<<n)-1;
  total[n]++;
  memset(N,0,n*sizeof(U));int l=0;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,l++)
   if((s[1+l/6]-63)>>(5-l%6)&1)N[i]|=1u<<j,N[j]|=1u<<i;
  int lo=n,hi=0;U A=0,B=0;
  for(int i=0;i<n;i++){
   int d=bc(N[i]);
   if(d<lo)lo=d,A=0;
   if(d==lo)A|=1u<<i;
   if(d>hi)hi=d,B=0;
   if(d==hi)B|=1u<<i;
  }
  int I=0,X=0;
  for(int i=0;i<n;i++)I+=((A>>i&1)&&!(N[i]&A)),X+=bc(N[i]&B)==1;
  int start=max(2,(n+hi-1)/hi);
  int rhs=2*(I+X+start);
  if(rhs>=n)continue;
  tested[n]++;
  if(find2(rhs))continue;
  U td=0;
  while(rhs<n&&!(td=findTD(start)))start++,rhs+=2;
  if(rhs>=n||find2(rhs))continue;
  int gamma=rhs+1;
  while(!find2(gamma))gamma++;
  if(count[n]++<15) cout<<s<<" n="<<n<<" d="<<lo<<":"<<hi<<" I="<<I<<" X="<<X
    <<" total="<<start<<" two="<<gamma<<" gap="<<gamma-rhs
    <<endl;
 }
 for(int i=3;i<S;i++)if(total[i]) cout<<"n="<<i<<" all="<<total[i]<<" nontrivial="<<tested[i]<<" counterexamples="<<count[i]<<endl;
}
