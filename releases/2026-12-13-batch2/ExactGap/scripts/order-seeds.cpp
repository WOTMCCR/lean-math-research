// Read connected graph6 skeletons, assigning every vertex a total degree 2..4 by adding leaves.
#include<bits/stdc++.h>
using namespace std;
using U=unsigned;
int low(U a){return __builtin_ctz(a);}
int pc(U a){return __builtin_popcount(a);}
using key = tuple<int,int,int>;
map<key,string> first;
long long scans=0;
int n,e,dist[16];U a[16],mx;
vector<U> by[16];
string id;
void go(int z,U t,U w){
 if(z<n){
   if(dist[z]<=2)go(z+1,t|(1u<<z),w);
   if(dist[z]<=3)go(z+1,t,w);
   go(z+1,t,w|(1u<<z));
   return;
 }
 ++scans;
 int ell=3*n-pc(t)+pc(w)-2*e;
 if(ell<=0)return;
 int q=0;
 for(int j=n;j>=1&&!q;j--)for(U u:by[j]){
   bool ok=true;
   for(U v=u;v;v&=v-1){
    int i=low(v);
    if(pc(a[i]&u)>int(1-((t>>i)&1)+((w>>i)&1))){ok=false;break;}
   }
   if(ok){q=j;break;}
 }
 int P=3*n-pc(t)-e-3*q;
 int sl=n+ell+4-6*P;
 if(sl<0)abort();
 int add=((1-P)%3+3)%3;
 if((P+add)<1) add=1-P;
 int start=n+ell+6*add;
 assert(start==2+sl+18*((P+add-1)/3));
 if(sl<=40){
   key z{sl,start,pc(w)};
   if(!first.count(z)) first[z]=id+" t="+to_string(t)+" w="+to_string(w)+" N="+to_string(n+ell)+" P="+to_string(P)+" q="+to_string(q)+" ℓ="+to_string(ell);
 }
}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int old=0;
 while(cin>>id){
   n=id[0]-63;assert(n<=12);e=0;
   if(n!=old){for(auto &v:by)v.clear();for(int u=1;u<(1<<n);u++)by[pc(u)].push_back(u);old=n;}
   memset(a,0,sizeof a);
   int k=0;
   for(int i=0;i<n;i++)for(int j=0;j<i;j++,k++)if((id[1+k/6]-63)&(32>>(k%6))) a[i]|=1u<<j,a[j]|=1u<<i,e++;
   bool ok=true;for(int i=0;i<n;i++){dist[i]=pc(a[i]);if(dist[i]>4)ok=false;}
   if(ok)go(0,0,0);
 }
 cout<<"assignments "<<scans<<"\n";
 set<int> seen;
 for(auto [z,s]:first){auto [sl,m,q]=z;if(!seen.insert(sl).second)continue;
 cout<<"sl "<<sl<<" start "<<m<<" "<<s<<"\n";}
}
