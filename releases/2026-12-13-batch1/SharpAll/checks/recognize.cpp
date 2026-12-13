// C++17 companion implementation, not formally verified.
// Input mode: --edges reads n m and m distinct zero-based undirected edges.
// Audit mode (default): exhaustive labeled graphs n=2..7, plus graph6 stdin n<=10.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Graph = vector<vector<int>>;
enum Kind { None, Tree, BareCycle, Attached, Theta };
const char *names[] = {"not-sharp","coded-tree","cycle","coded-tree-with-cycles","pure-theta"};
struct Answer {
    Kind kind = None;
    vector<vector<int>> cycles;
    vector<int> marks;
    array<int,3> lengths{};
    Answer(Kind k=None):kind(k){}
};
bool connected(const Graph& a) {
    vector<int> stack = {0};
    vector<bool> seen(a.size()); seen[0]=true;
    for(size_t i=0;i<stack.size();i++)for(int v:a[stack[i]])if(!seen[v]){
        stack.push_back(v);seen[v]=true;
    }
    return stack.size()==a.size();
}
// Precondition: a represents a connected simple graph on at least two vertices.
Answer recognize(const Graph& a) {
    int n=int(a.size());
    vector<int> hubs;
    bool pure=true;
    for(int v=0;v<n;v++) {
        if(a[v].size()>=3)hubs.push_back(v);
        if(a[v].size()!=2 && a[v].size()!=3)pure=false;
    }
    if(pure && hubs.empty())return n%4==0 ? None : BareCycle;
    vector<int> path;
    // Return the first non-degree-two endpoint. Save just the internal vertices.
    auto trace=[&](int u,int v){
        path.clear();
        while(a[v].size()==2){
            path.push_back(v);
            int w=a[v][0]==u ? a[v][1] : a[v][0];
            u=v;v=w;
        }
        return v;
    };
    if(pure && hubs.size()==2){
        int u=hubs[0],j=0;
        Answer theta(Theta);
        for(int v:a[u]){
            if(trace(u,v)!=hubs[1]){theta.kind=None;break;}
            theta.lengths[j++]=int(path.size())+1;
            if(theta.lengths[j-1]%4!=1){theta.kind=None;break;}
        }
        if(theta.kind==Theta)return theta;
    }
    Answer ans(Tree);
    vector<bool> erased(n);
    // Each degree-two chain is traversed at most twice in this pass.
    for(int u:hubs)for(int v:a[u])if(a[v].size()==2){
        if(trace(u,v)!=u || path.front()>path.back())continue;
        if((path.size()+1)%4!=2)return None;
        ans.kind=Attached;
        ans.cycles.push_back({u});
        ans.cycles.back().insert(ans.cycles.back().end(),path.begin(),path.end());
        for(size_t i=1;i<path.size();i++)erased[path[i]]=true;
    }
    int count=n-int(std::count(erased.begin(),erased.end(),true));
    int root=0;
    while(root<n && erased[root])root++;
    if(count<2)return None;
    vector<int> parent(n,-1),order={root},degree(n),mark(n,-1);
    parent[root]=root;
    for(size_t i=0;i<order.size();i++){
        int u=order[i];
        for(int v:a[u])if(!erased[v]){
            degree[u]++;
            if(parent[u]==v)continue;
            if(parent[v]!=-1)return None; // residual cycle
            parent[v]=u;order.push_back(v);
        }
        if(degree[u]==1)mark[u]=1;
        if(degree[u]>2)mark[u]=0;
    }
    if(int(order.size())!=count)return None;
    // Every child forces its parent's bit once the grandchildren are known.
    for(auto it=order.rbegin();it!=order.rend();++it){
        int u=*it,s=0;
        if(mark[u]==-1)return None;
        if(mark[u])ans.marks.push_back(u);
        for(int v:a[u])if(parent[v]==u)s+=mark[v];
        if(s>1)return None;
        if(u==root){if(s!=1)return None;continue;}
        int p=parent[u];
        if(mark[p]!=-1 && mark[p]!=1-s)return None;
        mark[p]=1-s;
    }
    return ans;
}
struct Stats {uint64_t all=0,quasi=0,count[5]{},sharpQ=0;};
Stats stats[11];
int pc(int m){return __builtin_popcount(m);}
vector<int> possible[11];
void audit(const Graph& a){
    int n=int(a.size());
    Answer ans=recognize(a);
    int masks[10]={},deg[10]={},m=0;
    for(int i=0;i<n;i++){
        for(int v:a[i])masks[i]|=1<<v;
        deg[i]=int(a[i].size());m+=deg[i];
    }
    m/=2;
    bool quasi=false;
    for(int v=0;v<n && m>=n && !quasi;v++)if(m-deg[v]==n-2){
        int seen=1<<(v==0),frontier=seen;
        while(frontier){
            int i=__builtin_ctz(frontier);frontier&=frontier-1;
            int fresh=masks[i]&~seen&~(1<<v);
            seen|=fresh;frontier|=fresh;
        }
        quasi=pc(seen)==n-1;
    }
    sort(deg,deg+n);
    int s=0,A=0;
    while(A<n && s+deg[A]<=m)s+=deg[A++];
    int g=n+1;
    for(int x:possible[n]){
        int i=0;
        while(i<n && (masks[i]&x))i++;
        if(i==n){g=pc(x);break;}
    }
    assert(g<=A+1 && (g==A+1)==(ans.kind!=None));
    if(ans.kind==Theta)assert(2*g==m+1 && 2*A==m-1 && m==n+1);
    if(quasi)assert(ans.kind!=Tree && ans.cycles.size()<=1);
    auto &r=stats[n];
    r.all++;r.count[ans.kind]++;r.quasi+=quasi;r.sharpQ+=quasi && ans.kind!=None;
}
void fillEdges(Graph& a, uint64_t bits){
    int n=int(a.size());for(auto& nbr:a)nbr.clear();
    for(int i=1;i<n;i++)for(int j=0;j<i;j++,bits>>=1)if(bits&1){
        a[i].push_back(j);a[j].push_back(i);
    }
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(argc==2 && string(argv[1])=="--edges"){
        int n,m;
        if(!(cin>>n>>m) || n<2 || m<n-1)return 2;
        Graph a(n);
        for(int i=0;i<m;i++){
            int u,v;
            if(!(cin>>u>>v) || min(u,v)<0 || max(u,v)>=n || u==v)return 2;
            a[u].push_back(v);a[v].push_back(u);
        }
        vector<int> stamp(n,-1);
        for(int u=0;u<n;u++)for(int v:a[u]){
            if(stamp[v]==u)return 2;
            stamp[v]=u;
        }
        if(!connected(a))return 2;
        Answer ans=recognize(a);
        cout<<names[ans.kind]<<'\n';
        if(ans.kind==Theta)cout<<"lengths "<<ans.lengths[0]<<" "<<ans.lengths[1]<<" "<<ans.lengths[2]<<'\n';
        for(auto& cycle:ans.cycles){cout<<"prune";for(int v:cycle)cout<<" "<<v;cout<<'\n';}
        if(!ans.marks.empty()){cout<<"marks";for(int v:ans.marks)cout<<" "<<v;cout<<'\n';}
        return 0;
    }
    if(argc!=1)return 2;
    for(int n=2;n<=10;n++)for(int k=2;k<=n;k++)for(int x=0;x<1<<n;x++)
        if(pc(x)==k)possible[n].push_back(x);
    for(int n=2;n<=7;n++){
        Graph a(n);
        for(int x=0;x<1<<(n*(n-1)/2);x++){fillEdges(a,x);if(connected(a))audit(a);}
    }
    string str;
    Graph a;
    while(cin>>str){
        int n=str[0]-63,N=n*(n-1)/2;
        assert(n>=8 && n<=10 && int(str.size())==1+(N+5)/6);
        a.resize(n);uint64_t bits=0;
        for(int i=0;i<N;i++){
            int c=str[1+i/6]-63;assert(c>=0 && c<64);
            if((c>>(5-i%6))&1)bits|=uint64_t(1)<<i;
        }
        fillEdges(a,bits);assert(connected(a));audit(a);
    }
    cout<<"n,inputs,negative,tree,cycle,attached,theta,quasi,sharp_quasi\n";
    for(int n=2;n<=10;n++){
        auto& r=stats[n];
        cout<<n<<","<<r.all;
        for(auto k:r.count)cout<<","<<k;
        cout<<","<<r.quasi<<","<<r.sharpQ<<'\n';
    }
}
