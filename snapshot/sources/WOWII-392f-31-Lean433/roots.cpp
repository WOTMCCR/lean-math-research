#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
inline int bitct(U x){return __builtin_popcount(x);}
inline int fst(U x){return __builtin_ctz(x);}
constexpr int MAXN=24;
U n, full, nd[MAXN], base1, base2, low, conflict[MAXN];
vector<U> subsets[MAXN+1];
long long total=0, unbal=0,valid=0,checked=0,viols=0;
U Dexample;
string key;
inline bool possible(U b1, U b2){
  for(U t:subsets[n]){
    U others=full&~(t|b2);
    while(others){
      int i=fst(others);U x=nd[i]&t;
      if(!x||(!(x&(x-1))&&!(b1>>i&1)))break;
      others&=others-1;
    }
    if(!others){Dexample=t;return true;}
  }
  return false;
}
U roots0, roots1;
bool rootCheck(U b1,U b2){
  checked++;
  if(possible(b1,b2))return false;
  viols++;
  cout<<"viol "<<key<<" n="<<n<<" b1="<<b1<<" b2="<<b2<<" nd=";
  for(int i=0;i<n;i++)cout<<nd[i]<<" ";
  cout<<endl;
  return true;
}
bool branch(U rem){
  U bad=rem;
  while(bad){
    int i=fst(bad);U cnf=conflict[i]&rem;
    if(cnf){
      if(branch(rem^(1u<<i)))return true;
      if(cnf>>i&1)return false;
      return branch(rem&~cnf);
    }
    bad&=bad-1;
  }
  valid++;
  if(!base1&&rem==low){
    for(int i=0;i<n;i++)if(rootCheck(1u<<i,0))return true;
    return false;
  }
  U raised=low&~rem;
  return rootCheck(base1|raised,base1&raised);
}
void check(){
  total++;
  low=base1=base2=0;
  for(int i=0;i<n;i++){
    int d=bitct(nd[i]);
    if(d<=2)low|=1u<<i;
    if(d<=1)base1|=1u<<i;
    assert(d>0);
  }
  if(!low)return;
  if(possible(base1,0))return;
  unbal++;
  for(U a=low;a;a&=a-1){
    int i=fst(a);U nn=0;
    for(U b=nd[i];b;b&=b-1)nn|=nd[fst(b)];
    conflict[i]=0;
    for(U b=low;b;b&=b-1)if(nn&nd[fst(b)]) conflict[i]|=b&-b;
  }
  if(viols<100)branch(low);
}
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  while(cin>>key){
    n=key[0]-63; full=(1u<<n)-1;
    if(subsets[n].empty())for(U i=0;i<=full;i++)if(bitct(i)==n/2)subsets[n].push_back(i);
    fill(nd,nd+n,0);
    for(int i=1,k=0;i<n;i++)for(int j=0;j<i;j++,k++)
      if((key[k/6+1]-63)>>(5-k%6)&1){
        nd[i]|=1u<<j;nd[j]|=1u<<i;
      }
    check();
    if(viols>=100)break;
  }
  cerr<<"total="<<total<<" base>half="<<unbal<<" legal="<<valid<<" rooted="<<checked<<" viols="<<viols<<endl;
}
