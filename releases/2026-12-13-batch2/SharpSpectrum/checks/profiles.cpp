// C++17 diagnostic, no Lean dependency. Do not compile with NDEBUG.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using u64=uint64_t;
struct Row {
  u64 inputs=0, positives=0, sequences=0, admissible=0, mixed=0;
  map<string, unsigned> verdicts;
  map<string,u64> labeled;
};
Row table[11];
vector<int> candidates[11];
int pc(int k){return __builtin_popcount(k);}
bool criterion(const string& d){
  int n=int(d.size()),s=0,l=0,t=0;
  for(char x:d){s+=x-'0';l+=x=='1';t+=x=='3';}
  if(s==2*n && !l && n%4)return true;
  if(s==2*n+2 && !l && n%4==2 && n>=10 && t==2)return true;
  if(s%2)return false;
  int r=s/2+1-n,x=n-3*l-7*r;
  return r>=0 && l+r>=2 && x>=0 && x%4==0 && t>=r;
}
void profile(int n,string d,int first=1){
  if(int(d.size())==n){
    auto& row=table[n];
    const auto it=row.verdicts.find(d);
    unsigned tag=it==row.verdicts.end()?0:it->second;
    row.sequences++;row.admissible+=criterion(d);row.mixed+=tag==3;
    if(criterion(d)!=bool(tag&2)){
      cerr<<"degree multiset mismatched "<<d<<" tag="<<tag<<endl;abort();
    }
    return;
  }
  for(int a=first;a<n;a++)profile(n,d+char('0'+a),a);
}
int autos(int n,const int adj[],int image[],int mask,int at=0){
  if(at==n)return 1;
  int res=0;
  for(int v=0;v<n;v++)if(!(mask&(1<<v)) && pc(adj[v])==pc(adj[at])){
    bool valid=true;
    for(int j=0;j<at;j++)if(((adj[at]>>j)&1)!=((adj[v]>>image[j])&1)){valid=false;break;}
    if(valid){image[at]=v;res+=autos(n,adj,image,mask|(1<<v),at+1);}
  }
  return res;
}
void audit(int n,u64 bits,bool iso){
  int adj[10]{};
  for(int j=1;j<n;j++)for(int i=0;i<j;i++,bits>>=1)if(bits&1){adj[i]|=1<<j;adj[j]|=1<<i;}
  int seen=1,front=1;
  while(front){
    int i=__builtin_ctz(front);front&=front-1;
    int fresh=adj[i]&~seen;seen|=fresh;front|=fresh;
  }
  if(pc(seen)<n){assert(!iso);return;}
  string d;int m=0;
  for(int i=0;i<n;i++){int k=pc(adj[i]);d+=char('0'+k);m+=k;}
  m/=2;sort(d.begin(),d.end());
  int g=n+1,a=0;
  for(int j=m;a<n && j>=d[a]-'0';a++)j-=d[a]-'0';
  for(int u:candidates[n]){
    int j=0;while(j<n && (u&adj[j]))j++;
    if(j==n){g=pc(u);break;}
  }
  int two=count(d.begin(),d.end(),'2'),l=count(d.begin(),d.end(),'1');
  assert(g<=a+1 && g<=a+two);
  bool sharp=g==a+1;
  Row& row=table[n];row.inputs++;row.verdicts[d]|=sharp?2:1;
  if(sharp){
    row.positives++;
    assert(g==(m+l)/2+1);
    if(n>=4)assert(two>=4 && two>=l+3*(m+1-n)+2);
    int scale=1;
    if(iso){
      int image[10]{};
      for(int i=2;i<=n;i++)scale*=i;
      int aut=autos(n,adj,image,0);
      assert(aut>0 && scale%aut==0);scale/=aut;
    }
    row.labeled[d]+=scale;
  }
}
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  for(int n=3;n<=10;n++){
    for(int k=2;k<=n;k++)for(int u=1;u<1<<n;u++)if(pc(u)==k)candidates[n].push_back(u);
    if(n<=7)for(u64 g=0;g<(u64(1)<<(n*(n-1)/2));g++)audit(n,g,false);
  }
  string s;
  while(cin>>s){
    int n=s[0]-63,N=n*(n-1)/2;
    assert(n>=8 && n<=10 && int(s.size())==1+(N+5)/6);
    u64 bits=0;
    for(int i=0;i<N;i++){
      int c=s[1+i/6]-63;assert(c>=0 && c<64);
      bits|=u64((c>>(5-i%6))&1)<<i;
    }
    audit(n,bits,true);
  }
  array<u64,11> expected{0,0,0,4,38,728,26704,1866256,11117,261080,11716571};
  cout<<"order,connected_inputs,observed_degree_sequences,positive_inputs,all_multisets,admissible,mixed,labeled_positive\n";
  for(int n=3;n<=10;n++){
    Row& row=table[n];assert(row.inputs==expected[n]);
    profile(n,"");
    u64 sum=0;for(auto& v:row.labeled)sum+=v.second;
    cout<<n<<','<<row.inputs<<','<<row.verdicts.size()<<','<<row.positives<<','<<row.sequences<<','<<row.admissible<<','<<row.mixed<<','<<sum<<'\n';
  }
  for(int n=3;n<=10;n++)for(auto& v:table[n].labeled)
    cout<<"labeled "<<v.first<<' '<<v.second<<" all-realizations-sharp="<<(table[n].verdicts[v.first]==2)<<'\n';
  cout<<"PASS: existential degree sequences (including absence checks), degree-two bound and labeled counts\n";
}
