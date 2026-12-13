#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

int main(int argc, char **argv) {
  int end = argc>1 ? atoi(argv[1]) : 7;
  assert(2<=end && end<=7);
  for(int n=2;n<=end;n++){
    int V=(1<<n)-1, tot=1<<(n*(n-1)/2), ok=0, de=0, ee=0, dbig=0, ebig=0;
    long long sets=0;
    for(int code=0;code<tot;code++){
      int nb[8]={}, N[128]={}, d[8][8]={}, ecc[8]={};
      int k=0;
      for(int i=0;i<n;i++) for(int j=0;j<i;j++,k++) if((code>>k)&1) {
        nb[i]|=1<<j; nb[j]|=1<<i;
      }
      for(int m=1;m<=V;m++) N[m]=N[m&(m-1)]|nb[__builtin_ctz(m)];
      int reach=1;
      while((reach|N[reach])!=reach) reach|=N[reach];
      if(reach!=V) continue;
      ok++;
      int r=n, diam=0, ind=n, sw=0, delta=0;
      for(int i=0;i<n;i++) {
        delta=max(delta,__builtin_popcount(nb[i]));
        int front=1<<i, hit=front;
        for(int j=1;hit!=V;j++){
          front=N[front]&~hit;
          for(int q=front;q;q&=q-1) d[i][__builtin_ctz(q)]=j;
          hit|=front;
          ecc[i]=j;
        }
        r=min(r,ecc[i]); diam=max(diam,ecc[i]);
      }
      int C=0,B=0;
      for(int i=0;i<n;i++){
        if(ecc[i]==r) C|=1<<i;
        if(ecc[i]==diam) B|=1<<i;
      }
      int cen=0;
      for(int i=0;i<n;i++){
        int mv=n;
        for(int q=C;q;q&=q-1) mv=min(mv,d[i][__builtin_ctz(q)]);
        cen=max(cen,mv);
      }
      for(int m=1;m<=V;m++){
        if(!(m&N[m]) && (m|N[m])==V) ind=min(ind,__builtin_popcount(m));
        int t=n;
        for(int q=m;q;q&=q-1){
          int i=__builtin_ctz(q);
          t=min(t,__builtin_popcount(m&~nb[i])-1);
        }
        sw=max(sw,t);
      }
      int comp[128]={};
      for(int m=1;m<=V;m++){
        int hit=m&-m;
        while((hit|(N[hit]&m))!=hit) hit|=N[hit]&m;
        comp[m]=1+comp[m&~hit];
      }
      int per=comp[B|N[B]];
      assert(ind+cen<=sw+2);
      assert(cen<=max(2,n-delta+1-ind));
      assert(cen<=1 || ind<=sw);
      if(ind+cen==sw+2) ee++;
      if(ind+per==sw+2) de++;
      if(cen>=2) ebig++;
      if(per>=2) dbig++;
      for(int b=1;b<=V;b++){
        sets++;
        assert(ind+comp[b|N[b]]<=sw+2);
      }
    }
    cout<<"n="<<n<<" connected="<<ok<<" subsets="<<sets<<" tight434d="<<de<<" tight434e="<<ee
        <<" comps>=2="<<dbig<<" ecc(C)>=2="<<ebig<<endl;
  }
}
