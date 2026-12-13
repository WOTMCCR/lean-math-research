// Targeted arithmetic search; no claim of exhaustiveness beyond the stated loop bounds.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using u=uint64_t;
using big=__uint128_t;
constexpr int M=3*5*7*11*13*16,L=17*19*23*29;
unsigned char ma[2*M],mb[2*L];
struct Item {u n,q,m,p; int k;};
struct Row {u x;big xx;int a,b;};
bool isquare(big x){
 u i=(u)sqrtl((long double)x);
 while((big)i*i>x) i--;
 while((big)(i+1)*(i+1)<=x) i++;
 return (big)i*i==x;
}
void addp(std::vector<u>& d,u p,int e,u n){
 int lim=d.size();
 for(int j=0;j<lim;j++){
   u x=d[j];
   for(int k=0;k<2*e && x<=(n-1)/p;k++){x*=p;d.push_back(x);}
 }
}
int main(int argc,char**argv){
 u N=argc>1?std::strtoull(argv[1],nullptr,10):4000000000ULL;
 if(!N||N>4000000000ULL)return 2;
 for(u i=0;i<M;i++){u j=i*i%M;ma[j]=ma[j+M]=1;}
 for(u i=0;i<L;i++){u j=i*i%L;mb[j]=mb[j+L]=1;}
 std::vector<std::vector<std::pair<int,int>>> ff(5001);
 for(int i=2;i<=5000;i++){int v=i;for(int d=2;d<=v;d++){
   if(v%d)continue;int j=0;while(v%d==0){v/=d;j++;}ff[i].emplace_back(d,j);
 }}
 std::vector<Item> items;
 for(u p=2;p<=2000;p++){
   if(ff[p].size()!=1||ff[p][0].second!=1)continue;
   u q=p*p;
   for(int k=2;q<=4000000;k++,q*=p){
     big q4=(big)q*q*q*q;
     for(u m=6;m<=5000&&m*q<=N;m++){
       if(m%p==0||ff[m].size()<2)continue;
       big mm=(big)m*m;big m6=mm*mm*mm;
       if(q4<=32*m6||q4>16*m6*m||q>mm)continue;
       items.push_back({m*q,q,m,p,k});
     }
   }
 }
 std::sort(items.begin(),items.end(),[](auto a,auto b){return a.n<b.n;});
 printf("targeted length candidates: %zu\n",items.size());fflush(stdout);
 std::vector<Row> rows;std::vector<u> d;u seen=0,pairs=0,hits=0;
 for(auto cand:items){
   auto [n,q,m,p,k]=cand;
   rows.clear();d.clear();d.push_back(1);
   addp(d,p,k,n);for(auto [l,r]:ff[m])addp(d,l,r,n);
   u F=n*n;
   for(auto h:d){
     u x=F/h-h;if(n%2)x/=2;
     big z=(big)x*x;
     rows.push_back({x,z,int(z%M),int(z%L)});
   }
   u a=n%2?n:2*n;
   pairs+=d.size()*(d.size()-1)/2;
   for(size_t i=0;i<rows.size();i++){
     auto& A=rows[i];
     for(size_t j=0;j<i;j++){
       auto& B=rows[j];
       if(!ma[A.a+B.a]||!mb[A.b+B.b])continue;
       if(!isquare(A.xx+B.xx))continue;
       if(std::gcd(a,std::gcd(A.x,B.x))>1)continue;
       printf("hit %lu %lu %lu N=%lu q=%lu p=%lu k=%d m=%lu\n",a,A.x,B.x,n,q,p,k,m);
       fflush(stdout);hits++;
     }
   }
   if(++seen%25000==0){printf("lengths %lu pairs %lu hits %lu\n",seen,pairs,hits);fflush(stdout);}
 }
 printf("final: lengths %lu pairs %lu hits %lu\n",seen,pairs,hits);
}
