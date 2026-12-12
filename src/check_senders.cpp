// Standalone witness replay. stdin is decompressed evidence/schemes9.txt.gz.
// No search routines, pivot basis, canonical generation or solver is imported.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
int line_number=0;
void require(bool v,const char* why){
    if(!v){cerr<<"REJECT line "<<line_number<<" "<<why<<endl;exit(1);}
}
int weight(int x){return __builtin_popcount(static_cast<unsigned>(x));}
int bit(int x){return 1<<x;}
int least(int x){return __builtin_ctz(static_cast<unsigned>(x));}

struct Catalogue {
    unordered_set<U> seen;
    U factorial[10]{1},labeled[10]{},extensions[10]{},classes[10]{};
    Catalogue(){for(int i=1;i<=9;i++)factorial[i]=i*factorial[i-1];}
    // Canonicalize by trying every permutation within each class of vertices
    // having equal multisets of neighbor degrees. Count all equal minima.
    void audit(int a[9],int no_triangle){
        U invariant[9]{};
        int isolates=0;
        for(int i=0;i<9;i++){
            isolates+=!a[i];
            for(int j=0;j<9;j++)if(a[i]&bit(j))
                invariant[i]+=U(1)<<(4*weight(a[j]));
        }
        U ordered[9];copy(invariant,invariant+9,ordered);sort(ordered,ordered+9);
        int candidates[9]{},p[9]{};
        for(int i=0;i<9;i++)for(int j=0;j<9;j++)
            if(ordered[i]==invariant[j])candidates[i]|=bit(j);
        U minimum=~U(0),aut=0;
        auto visit=[&](auto&& self,int i,int used,U word)->void{
            if(i==9){
                if(word<minimum){minimum=word;aut=1;}
                else if(word==minimum)aut++;
                return;
            }
            for(int S=candidates[i]&~used;S;S&=S-1){
                p[i]=least(S);
                U key=word;
                for(int j=0;j<i;j++)key=2*key+((a[p[i]]>>p[j])&1);
                self(self,i+1,used|bit(p[i]),key);
            }
        };
        visit(visit,0,0,0);
        require(aut && seen.insert(minimum).second,"isomorphic duplicate");
        // Deleting r isolates divides the number of triangle-free subsets by
        // 2^r and changes the isolate permutation factor of the stabilizer.
        require(aut%factorial[isolates]==0,"isolate stabilizer");
        for(int r=0;r<=isolates;r++){
            int n=9-r;
            U stab=(aut/factorial[isolates])*factorial[isolates-r];
            require(stab && factorial[n]%stab==0 && no_triangle%bit(r)==0,"invalid orbit");
            U orbit=factorial[n]/stab;
            classes[n]++;
            labeled[n]+=orbit;
            extensions[n]+=orbit*(no_triangle>>r);
        }
    }
    void finish()const{
        require(labeled[0]==1,"missing empty graph");
        for(int n=0;n<=9;n++){
            if(n)require(labeled[n]==extensions[n-1],"incomplete catalogue");
            cout<<"n="<<n<<" classes="<<classes[n]<<" labeled="<<labeled[n]
                <<" labeled extensions="<<extensions[n]<<'\n';
        }
    }
} catalogue;
long long schemes=0,equal_cases=0,tripartite=0,exceptional=0,collisions=0;
struct Comparison { int x,y,S; U blue; }; // x<0 denotes H. y<0 denotes a cross edge.
void check_line(const string& line){
    istringstream in(line);
    int a[9]{},q=0;
    for(int i=0;i<9;i++){
        require(bool(in>>a[i]) && 0<=a[i] && a[i]<512 && !(a[i]&bit(i)),"adjacency");
        for(int j=0;j<i;j++)require(((a[i]>>j)&1)==((a[j]>>i)&1),"asymmetry");
    }
    // Direct subset recurrence: an induced triangle through i exists iff
    // two of its neighbors in the subset are adjacent.
    bool independent[512]{true},tri[512]{};
    int safe=1;
    for(int S=1;S<=511;S++){
        int i=least(S),R=S^bit(i);
        independent[S]=independent[R] && !(R&a[i]);
        tri[S]=tri[R] || !independent[R&a[i]];
        if(!tri[S])safe++;
    }
    for(int x:a)require(!tri[x],"K4 in outer graph");
    catalogue.audit(a,safe);
    require(bool(in>>q) && q>=0 && q<=64,"witness count");
    schemes+=q;
    U pivot[9][9]{},all=0;
    bool unused[9]{};
    for(int k=0;k<q;k++){
        string text;
        require(bool(in>>text)&&text.size()==9,"pivot row");
        int owns[9],red[9]{};
        U id=U(1)<<k;
        all|=id;
        for(int x=0;x<9;x++){
            int y=owns[x]=int(text[x])-'1';
            require(y>=-1 && y<9,"pivot target");
            if(y<0){unused[x]=true;continue;}
            require((a[x]&bit(y)) && !(red[x]&bit(y)),"pivot edge or double assignment");
            red[x]|=bit(y);
            red[y]|=bit(x);
            pivot[x][y]|=id;
        }
        for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(a[i]&bit(j)){
            if(red[i]&bit(j)){
                require(!(red[i]&red[j]),"red triangle");
            }else{
                require(!(a[i]&a[j]&~(red[i]|red[j])),"blue triangle");
                if(owns[i]>=0 && owns[j]>=0){
                    int S=bit(i)|bit(j)|bit(owns[i])|bit(owns[j]);
                    require(tri[S],"two incompatible pivots");
                }
            }
        }
    }
    in>>ws;require(in.eof(),"trailing token");
    if(q==0){
        for(int i=0;i<9;i++){
            require(weight(a[i])==6,"graph with no schemes");
            for(int j=0;j<9;j++)if(!(a[i]&bit(j)))require(a[i]==a[j],"not K333");
        }
        tripartite++;
        cout<<"line "<<line_number<<" K333 (no rows)\n";
        return;
    }
    vector<Comparison> cols{{-1,-1,0,all}};
    for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(a[i]&bit(j))
        cols.push_back({i,j,0,all&~(pivot[i][j]|pivot[j][i])});
    for(int i=0;i<9;i++){
        for(int S=a[i];;S=(S-1)&a[i]){
            if(independent[S] && (S||!unused[i])){
                U color=0;
                for(int j=0;j<9;j++)if(S&bit(j))color|=pivot[i][j];
                cols.push_back({i,-1,S,color});
            }
            if(!S)break;
        }
    }
    const auto before=collisions, equal_before=equal_cases;
    sort(cols.begin(),cols.end(),[](Comparison u,Comparison v){return u.blue<v.blue;});
    for(size_t i=0;i<cols.size();i++)for(size_t j=i+1;j<cols.size()&&cols[i].blue==cols[j].blue;j++){
        auto [x,r,A,unused_code]=cols[i];
        auto [y,s,B,other_code]=cols[j];
        // The only omitted pairs are two cross types at the same outer
        // vertex. For terminals ab, ac a centre must miss b or c.
        if(x>=0 && x==y && r<0 && s<0)continue;
        require(x>=0 && y>=0 && r<0 && s<0,"unresolved non-cross comparison");
        // An exception at order 8 or less cannot be passed to the last step.
        for(int z:a)require(z!=0,"unresolved case with an isolated vertex");
        collisions++;
        if(!(A&~bit(y)) && !(B&~bit(x)))require(!(A|B),"empty-X comparison");
        if(A!=B || A==0)continue;
        equal_cases++;
        int D=511&~(A|bit(x)|bit(y));
        int types[4]{};
        for(int z=0;z<9;z++)if(D&bit(z))
            types[((a[z]>>x)&1)+2*((a[z]>>y)&1)]|=bit(z);
        for(int z=0;z<9;z++)if(types[0]&bit(z))
            require((types[0]&~bit(z)&~a[z])==0,"type 00 not a clique");
        bool found=false;
        for(int type:types)for(int H=type;H;H=(H-1)&type)if(weight(H)==3&&independent[H]){
            for(int z=0;z<9;z++)if((H&bit(z)) && (A&~a[z]))found=true;
        }
        require(found,"missing change-of-center witness");
    }
    if(collisions!=before){
        exceptional++;
        cout<<"line "<<line_number<<" cross pairs="<<collisions-before
            <<" equal nonempty="<<equal_cases-equal_before<<'\n';
    }
}
int main(){
    string line;
    while(getline(cin,line)){
        line_number++;
        check_line(line);
    }
    require(cin.eof(),"stream failure");
    catalogue.finish();
    // These totals identify the submitted instance. All logical checks
    // above run independently of the expected totals.
    require(line_number==103164 && schemes==3229561,"unexpected table size");
    require(tripartite==1 && exceptional==6 && collisions==40 && equal_cases==8,
            "unexpected exception counts");
    cout<<"Checked "<<schemes<<" explicit schemes. K333="<<tripartite
        <<" other exceptions="<<exceptional<<" cross pairs="<<collisions
        <<" equal nonempty cases="<<equal_cases<<endl;
}
