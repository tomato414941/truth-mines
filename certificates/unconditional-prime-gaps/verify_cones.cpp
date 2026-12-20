// Second exact verification. This file never reads the first verifier's
// tables. It constructs full homogeneous numerators at the active sites,
// then reduces their products in finite polynomial quotient rings.
#include <gmpxx.h>
#include <vector>
#include <array>
#include <map>
#include <set>
#include <iostream>
#include <fstream>
#include <future>
#include <chrono>
#include <stdexcept>
#include <algorithm>
#include <cstdint>
#include <string>
#include <tuple>
#include <utility>
using namespace std;
using Z=mpz_class;using Q=mpq_class;using V=vector<Z>;
void demand(bool ok,const char* msg) { if(!ok) throw runtime_error(msg); }
const auto start_time=chrono::steady_clock::now();
void report(const string& msg) {
    cerr<<chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-start_time).count()
        <<"s "<<msg<<endl;
}
Z powZ(int a,int b){demand(a>=0 && b>=0,"nonnegative powers");Z t;mpz_ui_pow_ui(t.get_mpz_t(),a,b);return t;}
Z ff(int n){demand(n>=0,"factorial argument");Z t;mpz_fac_ui(t.get_mpz_t(),n);return t;}
Z comb(int a,int b){demand(0<=b && b<=a,"binomial arguments");Z t;mpz_bin_uiui(t.get_mpz_t(),a,b);return t;}
void inc(V&x,const V&y,long v=1){
    if(x.size()<y.size())x.resize(y.size());
    for(size_t i=0;i<y.size();++i)x[i]+=v*y[i];
}
V prod(const V&x,const V&y){
    V z(x.size()+y.size()-1);
    for(size_t j=0;j<y.size();++j)for(size_t i=0;i<x.size();++i)
        mpz_addmul(z[i+j].get_mpz_t(),x[i].get_mpz_t(),y[j].get_mpz_t());
    return z;
}
V factorial(V a){for(size_t i=0;i<a.size();++i)a[i]*=ff(i);return a;}
V lift(const V&v,int d){
    if(!d)return v;
    V r(v.size());
    for(size_t i=0;i<v.size();++i)for(size_t j=0;j<=i;++j)r[j]+=v[i]*comb(i,j)*powZ(d,i-j);
    return r;
}
V cheb(int d,int cut,bool reversed){
    V v(d+1);
    for(int n=0;n<=d;++n){
        Z a;if(!(cin>>a))throw runtime_error("data");a*=powZ(cut,d);
        if(!n)v[0]+=a;else for(int k=0;k<=n;++k){
            Z u=a*n*comb(n+k,2*k)*powZ(4,k);
            Z w=powZ(cut,k)*(n+k);
            if(u%w!=0)throw runtime_error("noninteger");
            if((reversed?k:n-k)%2) v[k]-=u/w;else v[k]+=u/w;
        }
    }
    return v;
}
V fiber(const V&v,const V&w){
    V r(v.size()+w.size());
    for(size_t i=0;i<v.size();++i)for(size_t j=0;j<w.size();++j)
        r[i+j+1]+=v[i]*w[j]*ff(i)*ff(j)*(ff(49)/ff(i+j+1));
    return r;
}
array<V,5> g,h[2],k[2];
V W[5][5],b46{1};
const int C[2]={132,118};
Z dy=powZ(2,54),gd=dy*powZ(132,28),fd=dy*powZ(132,12),D[2];
Q simplex(int x,int y,bool numer){
    int m=numer?48:49,a=min(C[x],C[y]);
    auto& h0=numer?k:h;
    V q;
    for(int i=0;i<5;++i)for(int j=0;j<5;++j){
        V w=prod(W[i][j],W[0][0]);
        if(i&&j)inc(w,prod(W[i][0],W[0][j]),m-1);
        V pol=factorial(prod(lift(h0[x][i],C[x]-a),lift(h0[y][j],C[y]-a)));
        inc(q,prod(w,pol),(i||j)?m:1);
    }
    if(!numer)q=prod(q,W[0][0]);
    V pol=prod(b46,q);
    Z val=pol.back(),z=1;
    for(int i=int(pol.size())-2;i>=0;--i){z*=m+i+1;val=val*a+pol[i]*z;}
    Z den=ff(m)*z*D[x]*D[y]*powZ(125,numer?50:49);
    for(int i=0;i<98;++i)den*=gd;
    if(numer)den*=ff(49)*ff(49);
    Q result(val*powZ(a,m),den);result.canonicalize();return result;
}
using Point=pair<int,int>;
using Exps=array<int,4>; // s, t, s+t, s-t
using Terms=map<Exps,Z>;
struct Kernel {
    map<Point,Terms> value;
    Z den;
};
Z probe[2][17],pd[2];
int cap[2]={96,48};
Q read_input() {
    Z c0;cin>>c0;
    g[0]=cheb(28,132,false);
    for(int i=1;i<5;++i)g[i]=prod(g[0],cheb(12,132,false));
    for(int x=0;x<2;++x){
        D[x]=49*fd*dy*powZ(C[x],8);
        for(int i=0;i<5;++i){
            h[x][i]=cheb(8,C[x],true);
            if(!i)for(Z&v:h[x][0])v*=49*fd;
            k[x][i]=fiber(g[0],h[x][i]);
            if(i)inc(k[x][0],fiber(g[i],h[x][i]));
        }
    }
    for(int i=0;i<5;++i)for(int j=0;j<5;++j)
        W[i][j]=factorial(prod(g[i],g[j]));
    for(int b=0;b<2;++b) {
        pd[b]=dy*powZ(cap[b],16);
        for(int j=8;j<=16;++j) {
            Z z;demand(bool(cin>>z),"missing probe coefficient");
            probe[b][j]=z*powZ(cap[b],16-j);
        }
    }
    string s;demand(!(cin>>s),"excess data");
    Q c(c0,dy);c.canonicalize();return c;
}

// For a power (C-r-z)^j the finite exponential moments have a
// polynomial part in r and a constant times exp(-s(C-r)).
struct Term {
    int a,b,du,dv,i,j,mid;
    V f;
};
using Terms1=vector<Term>;
// The integral of a shifted band (or its actual derivative) on a
// coordinate ray. Accumulate each power of C-r, including the far face.
Terms1 moments(int band,bool y,bool deriv) {
    Terms1 result;
    int c=cap[band];
    for(int k=0;k<=16-int(deriv);++k) {
        int i=y?0:k+1,j=y?k+1:0;
        V f(17-int(deriv)-k);
        for(int a=max(8,k+int(deriv));a<=16;++a) {
            int n=a-k-int(deriv);
            Z weight=probe[band][a]*(ff(a)/ff(n));
            if((k+int(deriv))%2)weight=-weight;
            for(int z=0;z<=n;++z) {
                Z v=weight*comb(n,z)*powZ(c,n-z);
                if(z%2)f[z]-=v;else f[z]+=v;
            }
            if(n==0)result.push_back({y?0:c,y?c:0,!y,y,i,j,0,{-weight}});
        }
        result.push_back({0,0,0,0,i,j,0,move(f)});
    }
    return result;
}
// The transform of f(x+y) is (F(t)-F(s))/(s-t).
Terms1 sum_arg(const Terms1& x,const Terms1& y) {
    auto out=y;
    for(auto t:x) {
        for(Z& u:t.f)u=-u;
        out.push_back(move(t));
    }
    for(auto& t:out)++t.mid;
    return out;
}
struct Band {
    Terms1 x,y,dx,dy,sum,dsum;
    explicit Band(int i):x(moments(i,false,false)),y(moments(i,true,false)),
        dx(moments(i,false,true)),dy(moments(i,true,true)),
        sum(sum_arg(x,y)),dsum(sum_arg(dx,dy)){}
};
// Twice the transform of probe1Density, by its two half-planes
// and the sum-argument term.
void first(Kernel& k,const Band& b) {
    for(const Terms1* v:{&b.x,&b.y,&b.sum})
        for(auto& t:*v)k.value[{t.a,t.b}][{t.i,t.j,int(v!=&b.sum),t.mid}]+=t.f[0];
}
Kernel linear_site(int i) {
    Kernel r; r.den=2*pd[i];
    first(r,Band(i));
    return r;
}

// Compute the integral of a polynomial times exp((du*s+dv*t)*r).
// At a nonzero slope its antiderivative solves F'+slope*F=f.
// Loop over the input monomials, not over endpoint derivatives.
const Z unit=ff(33)*powZ(2,33);
void integrate(Kernel& out,int a,int b,int du,int dv,Exps ex,
        const V& f,int m,int sign) {
    if(!du&&!dv) {
        Z z;
        for(int n=0;n<int(f.size());++n)
            z+=f[n]*powZ(m,n+1)*(unit/(n+1));
        out.value[{a,b}][ex]+=sign*z;
        return;
    }
    int which=du?(dv?(du==dv?2:3):0):1;
    demand(which!=3 || du==-dv,"noncanonical ray");
    int d=du?du:dv;
    demand(abs(d)<=2 && f.size()<=33,"antiderivative scale");
    for(int r=0;r<int(f.size());++r) {
        Exps key=ex;key[which]+=r+1;
        Z bottom=f[r]*ff(r),top=bottom;
        for(int n=r+1;n<int(f.size());++n)
            top+=f[n]*(ff(n)/ff(n-r))*powZ(m,n-r);
        Z div=unit/powZ(abs(d),r+1);
        if(d<0 || r%2!=0) div=-div;
        div*=sign;
        out.value[{a,b}][key]-=bottom*div;
        out.value[{a-m*du,b-m*dv}][key]+=top*div;
    }
}
// Translate the four real-space lines of probe2KernelC separately.
// We never substitute an expression for their sum. A common 4 handles
// all halves and quarters in the original kernels.
Kernel double_site(int i,int j) {
    Kernel k;k.den=4*125*unit*pd[i]*pd[j];
    int m=min(cap[i],cap[j]);
    Band b(i),e(j);
    Kernel one;
    first(one,b);
    // Line 1, convolution of probe1Density with x, y and sum-argument terms.
    for(auto& [pt,row]:one.value)for(auto& [key,z]:row)
        for(auto& vec:{&e.x,&e.y,&e.dsum})for(auto& t:*vec) {
            Exps ex={key[0]+t.i,key[1]+t.j,key[2],key[3]+t.mid};
            k.value[{pt.first+t.a,pt.second+t.b}][ex]+=2*unit*z*t.f[0];
        }
    // min(r,z), 1_{z<r} and the difference of diagonal shifts give
    // (1-exp(-pr))/p^d for d=2,1,0 respectively.
    auto product=[&](int d,int coeff,const Terms1& l,const Terms1& r) {
        for(auto& x:l)for(auto& y:r) {
            V f=prod(x.f,y.f);
            for(int h=0;h<=1;++h)
                integrate(k,x.a+y.a,x.b+y.b,x.du+y.du-h,x.dv+y.dv-h,
                          {x.i+y.i,x.j+y.j,d,x.mid+y.mid},f,m,h?-coeff:coeff);
        }
    };
    // Line 2, corrMinConv1D and corrMinSymTensor.
    product(2,-1,b.dx,e.dx); product(2,-1,b.dy,e.dy);
    product(2, 1,b.dx,e.dy); product(2, 1,e.dx,b.dy);
    // Line 3, corrTailConv1D and probe2H2dC.
    product(1, 2,b.dx,e.x);  product(1, 2,b.y,e.dy);
    product(1,-2,e.x,b.dy);  product(1,-2,e.dx,b.y);
    product(1, 1,b.dx,e.dsum);product(1,-1,e.dx,b.dsum);
    product(1, 1,e.dy,b.dsum);product(1,-1,b.dy,e.dsum);
    // Line 4, probe2G2dC at the two diagonal shifts.
    product(0,4,e.x,b.y);    product(0,2,e.x,b.dsum);
    product(0,2,b.y,e.dsum); product(0,1,b.dsum,e.dsum);
    return k;
}
Kernel join(Kernel r,const Kernel& s) {
    Z q=lcm(r.den,s.den);
    for(auto& [p,row]:r.value)for(auto& [k,x]:row)x*=q/r.den;
    for(auto& [p,row]:s.value)for(auto& [k,x]:row)r.value[p][k]+=x*(q/s.den);
    r.den=q;
    return r;
}

// The variable u is 1/(s+t), z is s/(s+t). The matrix row n is
// the coefficient of u^n. In the two finite rings below the column
// variable will be z or 2z-1, respectively.
using Matrix=vector<V>;
void trim(V& v){while(!v.empty() && v.back()==0)v.pop_back();}
void trim_mat(Matrix& f){for(auto& row:f)trim(row);while(!f.empty() && f.back().empty())f.pop_back();}
void grow(Matrix& p,size_t h){if(p.size()<h)p.resize(h);}
void accumulate(Matrix& p,const Matrix& b,int times=1) {
    grow(p,b.size());
    for(size_t j=0;j<b.size();++j) inc(p[j],b[j],times);
}
void mult_add(Z& z,const Z& x,int k) {
    if(k>0)mpz_addmul_ui(z.get_mpz_t(),x.get_mpz_t(),k);
    if(k<0)mpz_submul_ui(z.get_mpz_t(),x.get_mpz_t(),-k);
}
void scale_add(Matrix& p,const Matrix& b,const Z& z) {
    if(z==0)return;
    grow(p,b.size());
    for(size_t j=0;j<b.size();++j) {
        const V& a=b[j];V& w=p[j];
        if(w.size()<a.size())w.resize(a.size());
        for(size_t t=0;t<a.size();++t)
            mpz_addmul(w[t].get_mpz_t(),a[t].get_mpz_t(),z.get_mpz_t());
    }
}
// Destructive product by the linear polynomial a+b*z.
void linear(V& v,int a,int b) {
    if(v.empty())return;
    v.emplace_back();
    for(int i=int(v.size())-1;i>=0;--i) {
        v[i]*=a;
        if(i)mult_add(v[i],v[i-1],b);
    }
}
struct Pole {
    int a,b,c;
    Pole operator+(const Pole& r) const {return {a+r.a,b+r.b,c+r.c};}
};
struct Rational {
    Matrix p;
    Pole d;
};
Pole common(const Kernel& k) {
    Pole d{0,0,0};
    for(auto& [_,row]:k.value)for(auto& [e,v]:row)if(v!=0){
        d.a=max(d.a,e[0]);d.b=max(d.b,e[1]);d.c=max(d.c,e[3]);
    }
    return d;
}
Rational numerator(const Terms& row,Pole d) {
    Matrix a;
    for(auto& [e,v]:row)if(v!=0){
        int n=e[0]+e[1]+e[2]+e[3];
        demand(n>=0 && d.a>=e[0] && d.b>=e[1] && d.c>=e[3],"homogeneity");
        V z(d.a-e[0]+1);z.back()=v;
        for(int j=e[1];j<d.b;++j)linear(z,1,-1);
        for(int j=e[3];j<d.c;++j)linear(z,-1,2);
        grow(a,n+1);inc(a[n],z);
    }
    trim_mat(a);
    return {move(a),d};
}

// On u^n P(z) / (z^a (1-z)^b (2z-1)^c), -d/ds is u*(n-(1-z)d/dz)
// acting on the rational z part. For -d/dt replace -(1-z) by z.
// Raise the two varying denominator exponents and keep the full numerator.
Rational derivative(const Rational& f,bool y) {
    auto [a,b,c]=f.d;
    Matrix p(f.p.size()+1);
    for(int n=0;n<int(f.p.size());++n)if(!f.p[n].empty()){
        V& row=p[n+1];row.resize(f.p[n].size()+2);
        for(int j=0;j<int(f.p[n].size());++j) {
            const auto& z=f.p[n][j];
            int x0=y ? n-a+j : a-j, x1=y ? b : n-b;
            mult_add(row[j],z,-x0);
            mult_add(row[j+1],z,3*x0-x1+(y?-2:2)*c);
            mult_add(row[j+2],z,2*(x1-x0+(y?c:-c)));
        }
    }
    return {move(p),{a+!y,b+y,c+1}};
}

// The first component has no selected tag. Each other component
// sums the four possible tags with its own slack polynomial.
array<Rational,3> insert_coord(Rational f,int origin,bool y) {
    const Pole d=f.d;
    array<Matrix,5> m;
    array<V,5> g0;
    for(int i=0;i<5;++i)g0[i]=lift(g[i],origin);
    for(int r=0;r<=40;++r){
        for(int i=0;i<5;++i)if(r<int(g0[i].size())) {
            // Put the accumulated polynomial over the new denominator.
            for(auto& row:m[i]){linear(row,y?1:0,y?-1:1);linear(row,-1,2);}
            scale_add(m[i],f.p,g0[i][r]);
        }
        if(r<40)f=derivative(f,y);
    }
    array<Rational,3> result;
    result[0]={move(m[0]),d+Pole{y?0:28,y?28:0,28}};
    for(int l=0;l<=1;++l) {
        Matrix u;
        for(int j=0;j<=8;++j) {
            // Before adding the next coefficient multiply by z or (1-z).
            for(auto& row:u)linear(row,y?1:0,y?-1:1);
            Matrix w;
            for(int k=1;k<5;++k)scale_add(w,m[k],h[l][k][j]*ff(j));
            w.insert(w.begin(),j+1,V{});
            accumulate(u,w);
        }
        // The j-th slack power is u^(j+1)/z^(j+1). The missing
        // z-power is 8-j, so process j from 0 upwards.
        result[1+l]={move(u),d+Pole{y?0:49,y?49:0,40}};
    }
    for(auto& r:result)trim_mat(r.p);
    return result;
}

// Compare two expansions by clearing the denominators independently
// at each translation, then comparing all bivariate polynomial coefficients.
bool equal_kernels(const Kernel& a,const Kernel& b) {
    Pole d=common(a)+common(b);
    set<Point> pts;
    for(auto* k:{&a,&b})for(auto& [p,_]:k->value)pts.insert(p);
    for(auto pt:pts) {
        Matrix value;
        if(auto z=a.value.find(pt);z!=a.value.end())
            scale_add(value,numerator(z->second,d).p,b.den);
        if(auto z=b.value.find(pt);z!=b.value.end())
            scale_add(value,numerator(z->second,d).p,-a.den);
        trim_mat(value);
        if(!value.empty())return false;
    }
    return true;
}

// Synthetic division modulo x^N by (1-k*x). Each step gives precisely
// the coefficient determined by the previous one.
void divide(V& v,int k) {
    for(size_t j=1;j<v.size();++j)mult_add(v[j],v[j-1],k);
}
// 2^degree P((1+x)/2) by a triangular change of basis.
V middle(V v,int degree) {
    demand(int(v.size())<=degree+1,"improper homogeneous numerator");
    for(int j=0;j<int(v.size());++j)v[j]<<=degree-j;
    for(int i=int(v.size())-2;i>=0;--i)
        for(int j=i;j<int(v.size())-1;++j)v[j]+=v[j+1];
    return v;
}
Matrix chart(Rational f,int N,bool diagonal) {
    auto [a,b,c]=f.d;
    for(V& row:f.p)if(!row.empty()) {
        if(diagonal) {
            row=middle(move(row),a+b+c);
            row.resize(N);
            for(int j=0;j<a;++j)divide(row,-1);
            for(int j=0;j<b;++j)divide(row,1);
        }else{
            row.resize(N);
            for(int j=0;j<b;++j)divide(row,1);
            for(int j=0;j<c;++j)divide(row,2);
            if(c%2)for(Z& v:row)v=-v;
        }
    }
    trim_mat(f.p);
    return move(f.p);
}
using Bundle=array<Matrix,9>;
Bundle leaf(const Kernel& kernel,Point pt,int depth,bool mid) {
    auto r=numerator(kernel.value.at(pt),common(kernel));
    auto first=insert_coord(move(r),pt.first,false);
    Bundle z;
    for(int i=0;i<3;++i) {
        auto second=insert_coord(move(first[i]),pt.second,true);
        for(int j=0;j<3;++j)z[i+3*j]=chart(move(second[j]),depth,mid);
    }
    return z;
}

// Use GMP's integer import/export for an independent signed Kronecker
// substitution. A fixed digit bias on the result permits ordinary
// unsigned extraction even when many consecutive coefficients are negative.
int nbits(const Z& x){return x==0?0:mpz_sizeinbase(x.get_mpz_t(),2);}
struct Box {
    int x0=0,x1=-1,y0=0,y1=-1,bit=0;
    explicit Box(const Matrix& m) {
        x0=y0=1000000;
        for(int x=0;x<int(m.size());++x)for(int y=0;y<int(m[x].size());++y){
            int b=nbits(m[x][y]);
            if(!b)continue;
            x0=min(x0,x);x1=max(x1,x);
            y0=min(y0,y);y1=max(y1,y);
            bit=max(bit,b);
        }
    }
    int width()const{return y1-y0+1;}
    int height()const{return x1-x0+1;}
};
using Word=uint64_t;
Z encode(const Matrix& m,Box b,int w,int d) {
    size_t n=size_t(b.height())*w*d;
    vector<Word> buf(n);
    Z z;
    for(int neg=0;neg<2;++neg) {
        if(neg)fill(buf.begin(),buf.end(),0);
        for(int i=b.x0;i<=b.x1;++i)
            for(int j=b.y0;j<int(m[i].size()) && j<=b.y1;++j){
                const Z& a=m[i][j];
                if(!a || (a<0)!=neg)continue;
                size_t pos=(size_t(i-b.x0)*w+j-b.y0)*d;
                size_t written=0;
                demand(nbits(a)<=64*d,"digit overflow");
                mpz_export(buf.data()+pos,&written,-1,sizeof(Word),0,0,a.get_mpz_t());
            }
        Z v;
        mpz_import(v.get_mpz_t(),n,-1,sizeof(Word),0,0,buf.data());
        if(neg)z-=v;else z=move(v);
    }
    return z;
}
Matrix decode(Z z,int rows,int cols,int d,int x0,int y0,int depth) {
    size_t n=size_t(rows)*cols*d;
    Z half=Z(1)<<(64*d-1);
    {
        vector<Word> buf(n);
        for(size_t i=d-1;i<n;i+=d)buf[i]=Word(1)<<63;
        Z bias;
        mpz_import(bias.get_mpz_t(),n,-1,sizeof(Word),0,0,buf.data());
        z+=bias;
    }
    demand(z>=0 && size_t(nbits(z))<=64*n,"signed recovery overflow");
    vector<Word> out(n);
    mpz_export(out.data(),nullptr,-1,sizeof(Word),0,0,z.get_mpz_t());
    Z().swap(z);
    Matrix f(x0+rows);
    for(int i=0;i<rows;++i) {
        V& r=f[x0+i];r.resize(min(y0+cols,depth));
        for(int j=0;j<cols && j+y0<depth;++j) {
            size_t at=(size_t(i)*cols+j)*d;
            auto& v=r[y0+j];
            mpz_import(v.get_mpz_t(),d,-1,sizeof(Word),0,0,out.data()+at);
            v-=half;
        }
    }
    trim_mat(f);
    return f;
}
Matrix convolution(const Matrix& a,const Matrix& b,int depth) {
    Box x(a),y(b);
    if(!x.bit||!y.bit||x.y0+y.y0>=depth)return {};
    // Both polynomials start at nonnegative powers. Discard entries
    // that already exceed the requested degree with the smallest possible partner.
    x.y1=min(x.y1,depth-1-y.y0);
    y.y1=min(y.y1,depth-1-x.y0);
    const int width=x.width()+y.width()-1;
    int radix=(x.bit+y.bit+nbits(Z(x.width()*x.height()))+2+63)/64;
    Z z=encode(a,x,width,radix);
    if(&a==&b)z*=z;
    else z*=encode(b,y,width,radix);
    return decode(move(z),x.height()+y.height()-1,width,radix,x.x0+y.x0,x.y0+y.y0,depth);
}
V fast_product(const V& a,const V& b) {
    if(a.empty()||b.empty())return {};
    if(a.size()*b.size()<5000)return prod(a,b);
    Matrix t=convolution(Matrix{a},Matrix{b},int(a.size()+b.size()));
    return t.empty()?V{}:move(t[0]);
}
void multiply_into(Bundle& z,const Bundle& a,const Bundle& b,int depth,int count) {
    for(int i=0;i<9;++i)for(int j=0;j<9;++j) {
        if((i%3 && j%3)||(i/3 && j/3))continue;
        if(&a==&b && i>j)continue;
        auto term=convolution(a[i],b[j],depth);
        accumulate(z[i+j],term,count*((&a==&b && i<j)?2:1));
    }
}

// Extract the remaining slack powers by the finite binomial partial
// fractions for (s^-a)(t^-b), with s+t=p. Index k>0 means 1/s^k,
// k<0 means 1/t^(-k). Each passive coordinate contributes an additional u.
using Slack=array<V,19>;
const Slack& background(int m,int left,int right) {
    static thread_local map<tuple<int,int,int>,Slack> memo;
    auto key=make_tuple(m,left,right);
    if(memo.count(key))return memo.at(key);
    auto& res=memo[key];
    for(int i=0;i<(left<0?1:5);++i)for(int j=0;j<(right<0?1:5);++j){
        V block=prod(W[i][j],W[0][0]);
        if(i && j)inc(block,prod(W[0][j],W[i][0]),m-1);
        if(i || j)for(Z& z:block)z*=m;
        for(int a=(left<0?0:1);a<=(left<0?0:9);++a)
            for(int b=(right<0?0:1);b<=(right<0?0:9);++b) {
                Z scale=1;
                if(a)scale*=ff(a-1)*h[left][i][a-1];
                if(b)scale*=ff(b-1)*h[right][j][b-1];
                auto add=[&](int k,const Z& c) {
                    V& v=res[k+9];
                    size_t delta=a+b-abs(k);
                    if(v.size()<block.size()+delta)v.resize(block.size()+delta);
                    Z r=c*scale;
                    for(size_t t=0;t<block.size();++t)
                        mpz_addmul(v[delta+t].get_mpz_t(),r.get_mpz_t(),block[t].get_mpz_t());
                };
                if(!a || !b)add(a-b,1);
                else{
                    for(int l=1;l<=a;++l)add(l,comb(a+b-l-1,a-l));
                    for(int l=1;l<=b;++l)add(-l,comb(a+b-l-1,b-l));
                }
            }
    }
    return res;
}
// For the ray e=(1,0) or (1,-1), the cone spanned by (1,1),e has
// density E_i(distance) E_{n-i}(other) / |det|. Form the first factor
// here, retaining a univariate polynomial for the second integration.
V ray_value(const Matrix& table,int order,int shift,const V& weights) {
    demand(order<int(weights.size()),"missing cone moments");
    V r(table.size()+shift+1);
    for(int n=0;n<int(table.size());++n) {
        const V& w=table[n];
        for(int j=0;j<min(order,int(w.size()));++j) {
            int i=order-j;
            if(!w[j] || !weights[i])continue;
            demand(n+shift>=i,"unabsorbed polynomial part");
            mpz_addmul(r[n+shift-i].get_mpz_t(),w[j].get_mpz_t(),weights[i].get_mpz_t());
        }
    }
    trim(r);
    return r;
}
const V& passive(int n) {
    static thread_local map<int,V> cache;
    if(!cache.count(n)){
        if(n==1)cache[n]=W[0][0];
        else cache[n]=fast_product(passive(n/2),passive(n-n/2));
    }
    return cache.at(n);
}
Q other_ray(const V& s,int m,int t) {
    V c=fast_product(s,passive(m-2));
    if(c.empty())return 0;
    Z denominator=ff(m+int(c.size())-2);
    Z multinomial=denominator/ff(m-1), power=powZ(t,m-1),ans;
    for(int j=0;j<int(c.size());++j) {
        ans+=c[j]*multinomial*power;
        if(j+1<int(c.size())) {
            demand(multinomial%(m+j)==0,"factorial reduction");
            multinomial/=m+j;
            power*=t;
        }
    }
    Q z(ans,denominator);z.canonicalize();return z;
}
using Triple=array<Q,3>;
struct Project {
    bool mid;
    int m,base,depth;
    Z den;
    map<tuple<int,int,int>,V> sums;
    Project(bool diag,const vector<const Kernel*>& factors):mid(diag),m(49-int(factors.size())),
        base(0),depth(0),den(powZ(125,98-m)){
        for(const auto* k:factors) {
            auto p=common(*k);base+=mid?p.c+56:p.a+28;
            den*=k->den;
        }
        for(int j=0;j<98;++j)den*=gd;
        depth=base+(mid?24:21);
        den*=ff(depth);
        if(mid)den<<=depth+1;
    }
    // Evaluate all active tag choices. Any tag still unassigned is
    // supplied by one of the m ordinary coordinates or the constant term.
    void take(Point v,int which,const Matrix& poly,int copies) {
        if(poly.empty())return;
        int i=which%3,j=which/3;
        int order=base+(mid?12*((i!=0)+(j!=0)):21*(i!=0));
        for(int x=0;x<2;++x)for(int y=0;y<2;++y) {
            if((i && i!=x+1)||(j && j!=y+1))continue;
            int X=C[x]-v.first,Y=C[y]-v.second;
            int t=mid?(X+Y)/2:Y;
            if(t<=0||X<Y)continue;
            int weight=copies;
            if(mid) {
                if(x>y)continue;
                demand((X-Y)%2==0,"nonintegral midpoint distance");
            }else{
                // The vertical cone is the horizontal cone with the
                // two coordinates, labels and translations exchanged.
                if(x>y && X==Y)continue;
                if(x==y && X!=Y)weight*=2;
            }
            const Slack& amp=background(m,i?-1:x,j?-1:y);
            auto& dst=sums[{min(x,y),max(x,y),t}];
            int d=mid?(X-Y)/2:X-Y;
            V w(depth+1);
            for(int l=1;l<=depth;++l)w[l]=powZ(d,l-1)*(ff(depth)/ff(l-1));
            auto append=[&](int k,const Matrix& a){
                const V& b=amp[k+9];
                if(b.empty())return;
                int increase=!mid && k>0?k:0;
                auto val=ray_value(a,order+increase,abs(k),w);
                // At the middle chart each factor includes 2^c. Restore
                // the unused part of the common power for missing tags.
                if(mid)for(Z& z:val)z<<=depth-order+abs(k);
                inc(dst,fast_product(val,b),weight);
            };
            append(0,poly);
            for(int dir:{1,-1}) {
                if((dir>0 && i)||(dir<0 && j))continue;
                if(!mid && dir>0) {
                    for(int k=1;k<=9;++k)append(k,poly);
                    continue;
                }
                Matrix a=poly;
                for(int k=1;k<=9;++k){
                    for(auto& row:a)if(!row.empty()){
                        row.resize(order);divide(row,-dir);
                    }
                    append(dir*k,a);
                }
            }
        }
    }
    void take(Point v,const Bundle& a,int copies=1){
        for(int k=0;k<9;++k)take(v,k,a[k],copies);
    }
    Triple finish()const{
        Triple out{};
        for(const auto& [index,v]:sums) {
            auto [x,y,t]=index;
            out[x+y]+=other_ray(v,m,t)/(den*D[x]*D[y]);
        }
        return out;
    }
};

// Projection commutes with addition. Work one coefficient of the
// two square-zero tag variables at a time to bound peak storage.
void last_product(Project& z,Point point,const Bundle& a,const Bundle& b,int multiplicity) {
    for(int t=0;t<9;++t) {
        Matrix value;
        int needed=z.base+(z.mid?12*((t%3!=0)+(t/3!=0)):(t%3?21:9));
        demand(needed<=z.depth,"missing residual degree");
        for(int i=0;i<=t;++i) {
            int j=t-i;
            if(i%3+j%3!=t%3 || (i%3 && j%3) || (i/3 && j/3))continue;
            if(&a==&b && i>j)continue;
            auto term=convolution(a[i],b[j],needed);
            accumulate(value,term,(&a==&b && i<j)?2:1);
        }
        z.take(point,t,value,multiplicity);
    }
}
bool keep(Point v,bool mid) {
    for(int a:C)for(int b:C) {
        int x=a-v.first,y=b-v.second;
        if(x>=y && (mid?x+y:y)>0)return true;
    }
    return false;
}
Point total(Point x,Point y){return {x.first+y.first,x.second+y.second};}
string point(Point v){return to_string(v.first)+","+to_string(v.second);}
using Dict=map<Point,Bundle>;
Triple small(bool mid,const Kernel& a,const Kernel* b=nullptr) {
    vector<const Kernel*> factors{&a};
    if(b)factors.push_back(b);
    Project z(mid,factors);
    Dict u,v;
    auto part=[&](const Kernel& k,Point p)->const Bundle&{
        Dict& rows=(&k==&a)?u:v;
        if(!rows.count(p))rows[p]=leaf(k,p,z.depth,mid);
        return rows.at(p);
    };
    for(const auto& [p,r]:a.value) {
        if(!b) {
            if(keep(p,mid))z.take(p,part(a,p));
        }else for(const auto& [q,s]:b->value) {
            if(b==&a && q<p)continue;
            Point t=total(p,q);
            if(!keep(t,mid))continue;
            last_product(z,t,part(a,p),part(*b,q),b==&a && p!=q?2:1);
        }
    }
    return z.finish();
}
pair<Triple,Triple> large(bool mid,const Kernel& h,const Kernel& outer) {
    Project triple(mid,{&outer,&h,&h}),four(mid,{&h,&h,&h,&h});
    int depth=max(triple.depth,four.depth);
    Dict pair;
    map<Point,int> freq;
    {
        Dict site;
        for(auto& [p,t]:h.value)site[p]=leaf(h,p,depth,mid);
        for(auto& [p,x]:site)for(auto& [q,y]:site) {
            Point t=total(p,q);
            if(++freq[t]==1)multiply_into(pair[t],x,y,depth,1);
            else demand(q<p,"ambiguous pair of translations");
        }
    }
    for(auto& [p,raw]:outer.value) {
        Bundle s;
        for(auto& [q,y]:pair) {
            Point t=total(p,q);
            if(!keep(t,mid))continue;
            if(s[0].empty())s=leaf(outer,p,triple.depth,mid);
            report(string(mid?"middle ":"axis ")+"three "+point(p)+" + "+point(q));
            last_product(triple,t,s,y,freq[q]);
        }
    }
    // Every single translation is (0,0), (48,0), or (0,48).
    // Sorting each four-element multiset proves that the two pair
    // representatives multiply to the same value for every ordering.
    map<array<Point,4>,int> choices;
    for(auto& [p,x]:h.value)for(auto& [q,y]:h.value)
        for(auto& [s,b]:h.value)for(auto& [t,c]:h.value) {
            array<Point,4> v={p,q,s,t};
            sort(v.begin(),v.end());
            ++choices[v];
        }
    for(auto& [v,w]:choices) {
        Point p=total(v[0],v[1]),q=total(v[2],v[3]),t=total(p,q);
        if(!keep(t,mid))continue;
        report(string(mid?"middle ":"axis ")+"four "+point(t));
        last_product(four,t,pair.at(p),pair.at(q),w);
    }
    return {triple.finish(),four.finish()};
}
Triple plus3(Triple a,const Triple& b){
    for(int k=0;k<3;++k)a[k]+=b[k];
    return a;
}
Q delta(const Triple& t) {return t[0]+(t[0]-t[1])+(t[2]-t[1]);}
void show(const string& name,const Q& x) {
    Z v=x.get_num()*powZ(10,16),r;
    mpz_fdiv_q(r.get_mpz_t(),v.get_mpz_t(),x.get_den_mpz_t());
    cout<<name<<" "<<r<<endl;
}

// Only invoked after computing the eight independent values.
Kernel read_kernel(istream& s) {
    Kernel k;
    size_t count=0;
    demand(bool(s>>k.den>>count) && k.den>0 && count<=100000,"invalid kernel size");
    for(size_t i=0;i<count;++i) {
        int x,y;
        Exps p{};
        Z v;
        demand(bool(s>>x>>y),"missing point");
        for(int& h:p)demand(bool(s>>h) && -4<=h && h<=40,"bad exponent");
        demand(bool(s>>v) && v!=0,"bad coefficient");
        demand(k.value[{x,y}].emplace(p,v).second,"duplicate coefficient");
    }
    return k;
}

int main(int argc,char** argv) try {
    demand(argc==3,"usage: verify_cones input exact-values");
    ifstream input(argv[1]);
    demand(bool(input),"missing input");
    auto* old=cin.rdbuf(input.rdbuf());
    Q c=read_input();
    cin.rdbuf(old);

    // Ordinary simplex moments, also for the two integrated free fibers.
    for(int i=0;i<46;++i)b46=prod(b46,W[0][0]);
    Q v0=(1-2*c+2*c*c)*simplex(0,0,false)+(2*c-2*c*c)*simplex(0,1,false)
        +c*c*simplex(1,1,false);
    Q J=49*(2*simplex(0,1,true)-simplex(1,1,true));
    show("v0",v0);show("J",J);
    demand(Q(104441498)/100000000<=v0 && v0<=Q(104441537)/100000000,"background");
    demand(J>=Q(39576576)/10000000,"prime numerator");
    report("passive simplex and marginal integrals");

    Kernel h1=linear_site(1),h2=double_site(1,1),l1=linear_site(0);
    // The two orderings give identical kernels by commutativity.
    Kernel lh=double_site(0,1),hl=double_site(1,0);
    demand(equal_kernels(lh,hl),"mixed probe ordering");
    auto both=[](const Kernel& x,const Kernel* y=nullptr) {
        auto a=small(false,x,y);
        auto b=small(true,x,y);
        return plus3(a,b);
    };
    auto outer=join(l1,h2);
    auto axis=async(launch::async,[&] {return large(false,h1,outer);});
    auto diag=async(launch::async,[&] {return large(true,h1,outer);});
    Kernel ll=double_site(0,0);
    Q v1=49*delta(both(ll));
    auto l=both(l1);
    Q vL=49*((-2+4*c)*l[0]+(2-4*c)*l[1]+2*c*l[2]+48*delta(both(l1,&l1)));
    show("v1ll",v1);show("vL",vL);
    Q v2lh=4704*delta(both(lh,&h1));
    Q v2hh=1176*delta(both(h2,&h2));
    show("v2lh",v2lh);show("v2hh",v2hh);
    auto [r3,r4]=axis.get();
    auto [s3,s4]=diag.get();
    Q v3=110544*delta(plus3(r3,s3));
    auto hh=both(h1,&h1);
    Q v4=2352*((-1+2*c)*hh[0]+(1-2*c)*hh[1]+c*hh[2])
         +1271256*delta(plus3(r4,s4));
    show("v3",v3);show("v4",v4);
    report("three and four probes");

    Q A=v1+vL+v2lh+v2hh+v3+v4;
    demand(100000000*A > -104441498 && 100000000*A < -5547632,"active sum");
    demand(v0+A>0 && 6247*J>25000*(v0+A),"ratio");
    show("J/I",J/(v0+A));

    // Read the first program's results only after finishing all evaluations.
    ifstream file(argv[2]);
    for(const Q& q:{v0,J,v1,vL,v2lh,v2hh,v3,v4}) {
        Q v;
        demand(bool(file>>v) && v.get_den()>0,"missing or invalid reference");
        v.canonicalize();
        demand(q==v,"exact value mismatch");
    }
    for(const auto* k:{&l1,&h1,&ll,&lh,&h2})
        demand(equal_kernels(*k,read_kernel(file)),"exact kernel mismatch");
    cout<<"PASS all five exact site transforms agree"<<endl;
    string extra;
    demand(!(file>>extra) && file.eof(),"trailing output");
    cout<<"PASS all eight rational values agree exactly"<<endl;
    return 0;
} catch(const exception& e) {
    cerr<<e.what()<<endl;
    return 2;
}
