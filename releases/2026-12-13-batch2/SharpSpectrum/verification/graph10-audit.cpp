#include <array>
#include <algorithm>
#include <iostream>
#include <cassert>
#include <cstdlib>
#include <string>
#include <map>
using namespace std;

constexpr int n=10,N=1<<n,F=N-1;
using A10=array<int,n>;

int g(const A10& adj,const array<int,N>& card){
 int forced=0;
 for(auto b:adj)if((b&(b-1))==0) forced|=b;
 int cov0=0;
 for(int q=forced;q;q&=q-1)cov0|=adj[__builtin_ctz((unsigned)q)];
 if(cov0==F) return card[forced];
 int options=F^forced;
 for(int size=1;size<=n;size++){
   for(int s=options;s;s=(s-1)&options){
     if(card[s]!=size)continue;
     int cov=cov0;
     for(int q=s;q;q&=q-1) cov|=adj[__builtin_ctz((unsigned)q)];
     if(cov==F)return card[forced]+size;
   }
 }
 abort();
}

bool shape(const A10&D,int m){
 int l=count(D.begin(),D.end(),1),t=count(D.begin(),D.end(),3),r=m+1-n;
 const int q=n-3*l-7*r;
 return (m==n&&l==0)||(m==n+1&&l==0&&t==2)||(r>=0&&l+r>=2&&q>=0&&q%4==0&&t>=r);
}

int main(){
 ios::sync_with_stdio(false); cin.tie(nullptr);
 array<int,N> card{};
 for(int s=1;s<N;s++)card[s]=card[s/2]+s%2;
 string line;
 long long fixtures=0,sharp=0;
 map<A10,pair<int,string>> found;
 while(getline(cin,line)){
   if(line.empty())continue;
   if(line.rfind(">>graph6<<",0)==0)line.erase(0,10);
   if(line.empty())continue;
   assert(line[0]==n+63&&line.size()==9);
   A10 A{}; int i=0,m=0;
   for(int v=0;v<n;v++)for(int u=0;u<v;u++,i++)
     if(((line[1+i/6]-63)>>(5-i%6))&1){A[v]|=1<<u;A[u]|=1<<v;m++;}
   A10 D{};
   for(int u=0;u<n;u++){assert(A[u]);D[u]=card[A[u]];}
   sort(D.begin(),D.end());int a=0,s=0;
   for(int d:D){if(s+d>m)break;a++;s+=d;}
   int gamma=g(A,card), c2=count(D.begin(),D.end(),2);
   assert(gamma<=a+c2&&gamma<=a+1);
   if(gamma==a+1){
     assert(shape(D,m));
     sharp++;
     if(++found[D].first==1)found[D].second=line;
   }
   fixtures++;
 }
 assert(fixtures==11716571);
 A10 p;
 auto verify=[&](auto&& self,int j,int k,int s)->void{
   if(j==n){
     bool ok= s%2==0 && shape(p,s/2);
     assert(ok==(found.find(p)!=found.end()));
     return;
   }
   for(int i=k;i<=n+1;i++){p[j]=i;self(self,j+1,i,s+i);}
 };
 verify(verify,0,1,0);
 cout<<"n="<<n<<", exact total domination, all nonisomorphic connected graph6 fixtures="<<fixtures<<", sharp="<<sharp<<'\n';
 for(const auto& [D,info]:found){int sum=0; for(int d:D){cout<<d<<' ';sum+=d;}cout<<": m="<<sum/2<<", count="<<info.first<<", example="<<info.second<<'\n';}
 cout<<"PASS\n";
}
