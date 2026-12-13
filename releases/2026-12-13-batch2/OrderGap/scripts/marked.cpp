#include<bits/stdc++.h>
using namespace std;
using U=unsigned;
int low(U a){return __builtin_ctz(a);}
int pc(U a){return __builtin_popcount(a);}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 string s;
 using key=tuple<int,int,int,int>;
 map<key,long long> counts;
 map<key,string> first;
 int best=-19;
 while(cin>>s){
   int n=s[0]-63, m=0;U a[19]={},all=(1u<<n)-1,u=0;int k=0;
   for(int i=0;i<n;i++)for(int j=0;j<i;j++,k++)if((s[1+k/6]-63)&(32>>(k%6))) a[i]|=1u<<j,a[j]|=1u<<i,m++;
   for(int i=0;i<n;i++) if(pc(a[i])<=2)u|=1u<<i;
   int mx=14*n-4*m;if(mx<=0)continue;
   int val[1<<15];memset(val,0,4*(1<<n));
   for(U y=all;y;y=(y-1)&all){
     U b=0;bool ok=true;
     for(U z=y;z;z&=z-1){int i=low(z);U p=a[i]&y;if(!p)continue;if(p&(p-1)){ok=false;break;} b|=1u<<i;}
     if(ok)val[u&~b]=max(val[u&~b],pc(y));
   }
   for(U r=u;r;r&=r-1){
     U b=r&-r;
     for(U y=u^b;;y=(y-1)&(u^b)){val[y]=max(val[y],val[y|b]);if(!y)break;}
   }
   for(U y=u;;y=(y-1)&u){
     int t=pc(y);int f=mx-5*t-18*val[y];if(f>=-1){key z{n,m,t,f};counts[z]++;if(!first.count(z)) first[z]=s+" "+to_string(y);}
     if(f>best){best=f;cerr<<best<<" "<<s<<" "<<y<<endl;}
     if(y==0)break;
   }
 }
 for(auto [z,c]:counts){ auto [n,m,t,f]=z; cout<<n<<" "<<m<<" "<<t<<" "<<f<<" "<<c<<" "<<first[z]<<"\n"; }
}
