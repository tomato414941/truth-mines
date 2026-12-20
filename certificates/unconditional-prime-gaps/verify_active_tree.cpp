// Exact Laurent coefficients for the six active terms.
// Build with g++ -O3 -std=c++20 -pthread verify_active_tree.cpp -lgmpxx -lgmp
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <future>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;
using Z = mpz_class;
using V = vector<Z>;
using Clock = chrono::steady_clock;
const auto start = Clock::now();
long elapsed() { return chrono::duration_cast<chrono::seconds>(Clock::now() - start).count(); }
void check(bool x, const string& s) { if (!x) throw runtime_error(s); }
Z power(const Z& a,int n) {
    check(n>=0,"negative power");
    Z b;
    mpz_pow_ui(b.get_mpz_t(),a.get_mpz_t(),n);
    return b;
}
Z fact(int k) { check(k>=0,"negative factorial"); Z z; mpz_fac_ui(z.get_mpz_t(),k); return z; }
Z choose(int n,int k) { Z z; mpz_bin_uiui(z.get_mpz_t(),n,k); return z; }
int bits(const Z& a) { return a==0 ? 0 : int(mpz_sizeinbase(a.get_mpz_t(),2)); }
void mac(Z& r,const Z& a,const Z& b) { mpz_addmul(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t()); }
void mac(Z& r,const Z& a,int b) {
    if (b>0) mpz_addmul_ui(r.get_mpz_t(),a.get_mpz_t(),b);
    if (b<0) mpz_submul_ui(r.get_mpz_t(),a.get_mpz_t(),-b);
}
V mul(const V& a,const V& b) {
    V r(a.size()+b.size()-1);
    for(size_t i=0;i<a.size();++i) if(a[i]!=0)
        for(size_t j=0;j<b.size();++j) if(b[j]!=0) mac(r[i+j],a[i],b[j]);
    return r;
}
void add(V& a,const V& b,const Z& c=1) {
    if(a.size()<b.size()) a.resize(b.size());
    for(size_t i=0;i<b.size();++i) mac(a[i],b[i],c);
}
V scaled(V a,const Z& c) { for(Z& v:a) v*=c; return a; }
V shift(const V& a,int h) {
    V b(a.size());
    for(size_t j=0;j<a.size();++j) for(size_t i=0;i<=j;++i)
        mac(b[i],a[j],choose(j,i)*power(h,j-i));
    return b;
}
V deriv(const V& a) {
    V b;
    for(size_t j=1;j<a.size();++j) b.push_back(a[j]*j);
    return b;
}
V transform(const V& a) {
    V r(1+a.size());
    for(size_t j=0;j<a.size();++j) r[j+1]=a[j]*fact(j);
    return r;
}
// Return scale c^degree times the Chebyshev expansion on [0,c].
V cheb(const V& a,int c) {
    const int n=int(a.size())-1;
    V t0{1},t1{-c,2},v;
    add(v,t0,a[0]*power(c,n));
    for(int k=1;k<=n;++k) {
        add(v,t1,a[k]*power(c,n-k));
        V t2=mul(t1,{-2*c,4});
        add(t2,t0,-c*c);
        t0=move(t1); t1=move(t2);
    }
    return v;
}
const Z dy=power(2,54);
const Z dg=dy*power(132,28), df=dy*power(132,12);
const int cut[2]={132,118};
const Z dh[2]={49*df*dy*power(132,8),49*df*dy*power(118,8)};
const Z db[2]={dy*power(96,16),dy*power(48,16)};
Z star;
V G[5], H[2][5], W[5][5], P[2];
void read_witness(istream& in) {
    auto row=[&](int n) {
        V r(n);
        for(Z& z:r) check(bool(in>>z),"malformed witness");
        return r;
    };
    star=row(1)[0];
    G[0]=cheb(row(29),132);
    for(int i=1;i<=4;++i) G[i]=mul(G[0],cheb(row(13),132));
    for(int k=0;k<2;++k) for(int i=0;i<=4;++i) {
        V v=shift(cheb(row(9),cut[k]),cut[k]);
        for(int j=1;j<=8;j+=2) v[j]=-v[j];
        if(i==0) v=scaled(v,49*df);
        H[k][i]=transform(v);
    }
    for(int k=0;k<2;++k) {
        const int c=k?48:96;
        V a=row(9),t{1};
        for(int j=0;j<=16;++j) {
            if(j>=8) add(P[k],t,a[j-8]*power(c,16-j));
            t=mul(t,{c,-1});
        }
    }
    string leftover;
    check(!(in>>leftover),"excess input");
    for(int i=0;i<5;++i) {
        check(G[i].size()==size_t(i==0?29:41),"profile degree mismatch");
        for(int k=0;k<2;++k) check(H[k][i].size()==10,"slack degree mismatch");
        for(int j=0;j<5;++j) W[i][j]=transform(mul(G[i],G[j]));
    }
}

using Pt=pair<int,int>;
// A term at (a,b) is exp(-as-bt) / (s^i t^j (s+t)^k (s-t)^l).
using Den=array<int,4>;
using Raw=map<Pt,map<Den,Z>>;
struct Mode { int a,b,u,v,i,j; V f; };
vector<Mode> modes(int which) {
    const int c=which?48:96;
    vector<Mode> res;
    V f=P[which];
    for(int r=1;!f.empty();++r,f=deriv(f)) {
        const Z h=shift(f,c)[0];
        res.push_back({0,0,0,0,r,-1,scaled(f,-1)});
        res.push_back({0,0,0,0,-1,r,f});
        if(h!=0) {
            res.push_back({c,0,1,0,r,-1,{h}});
            res.push_back({0,c,0,1,-1,r,{-h}});
        }
    }
    return res;
}
const Z mult=[]()->Z{
    Z z=1;
    for(int j=1;j<=33;++j) mpz_lcm_ui(z.get_mpz_t(),z.get_mpz_t(),j);
    return z*8;
}();
Raw one(int i) {
    Raw res;
    for(const Mode& x:modes(i)) res[{x.a,x.b}][{x.i,x.j,1,1}]+=x.f[0];
    return res;
}
Raw two(int index1,int index2) {
    const int m=(index1||index2)?48:96;
    Raw out;
    auto first=modes(index1),second=modes(index2);
    for(const Mode& x:first) for(const Mode& y:second) {
        int a=x.a+y.a,b=x.b+y.b;
        int i=x.i+y.i,j=x.j+y.j;
        out[{a,b}][{i,j,1,2}]+=mult*x.f[0]*y.f[0];
        const int u=x.u+y.u,v=x.v+y.v;
        const V f=mul(x.f,y.f);
        for(int h=0;h<=1;++h) {
            const int U=u-h,Vv=v-h;
            const int sg=h?-1:1;
            if(U==0 && Vv==0) {
                for(int r=1;r<=int(f.size());++r) {
                    check(mult%r==0,"integral denominator");
                    out[{a,b}][{i-1,j-1,2,2}]+=sg*f[r-1]*power(m,r)*(mult/r);
                }
                continue;
            }
            int pos,scale;
            if(Vv==0) { pos=0;scale=U; }
            else if(U==0) { pos=1;scale=Vv; }
            else if(U==Vv) { pos=2;scale=U; }
            else { check(U==-Vv,"unexpected exponent"); pos=3;scale=U; }
            const V fm=shift(f,m);
            for(int r=0;r<int(f.size());++r) {
                Den d{i-1,j-1,2,2};
                d[pos]+=r+1;
                Z den=power(scale,r+1);
                check(mult%den==0,"non-integral scaling");
                Z c=sg*(r%2?-1:1)*fact(r)*(mult/den);
                out[{a-U*m,b-Vv*m}][d]+=c*fm[r];
                out[{a,b}][d]-=c*f[r];
            }
        }
    }
    return out;
}

// Homogeneous Laurent table. Entry (n,i) multiplies p^(-n) (p/q)^i.
// q=s at the axis, q=s-t at the middle ray; p=s+t throughout.
struct A {
    int a=0,b=-1,l=0,h=-1;
    V v;
    A()=default;
    A(int a,int b,int l,int h):a(a),b(b),l(l),h(h) {
        if(a<=b && l<=h) v.resize(size_t(b-a+1)*(h-l+1));
    }
    int width() const { return h-l+1; }
    bool empty() const { return v.empty(); }
    Z& operator()(int n,int i) { return v[size_t(n-a)*width()+i-l]; }
    const Z& operator()(int n,int i) const { return v[size_t(n-a)*width()+i-l]; }
    int maxbit() const { int r=0;for(auto& x:v) r=max(r,bits(x)); return r; }
    void trim(int floor=-10000) {
        int i0=h+1,i1=l-1,j0=b+1,j1=a-1;
        for(int n=a;n<=b;++n) for(int i=max(floor,l);i<=h;++i) if((*this)(n,i)!=0) {
            i0=min(i,i0); i1=max(i,i1); j0=min(j0,n); j1=max(j1,n);
        }
        if(i0>i1) { *this=A{}; return; }
        if(i0==l && i1==h && j0==a && j1==b) return;
        A r(j0,j1,i0,i1);
        for(int n=j0;n<=j1;++n) for(int i=i0;i<=i1;++i) swap(r(n,i),(*this)(n,i));
        *this=move(r);
    }
    void plus(const A& z,int c=1) {
        if(z.empty()) return;
        if(empty()) { *this=z; if(c!=1) for(auto& x:v) x*=c; return; }
        if(a>z.a || b<z.b || l>z.l || h<z.h) {
            A r(min(a,z.a),max(b,z.b),min(l,z.l),max(h,z.h));
            for(int n=a;n<=b;++n) for(int i=l;i<=h;++i) swap((*this)(n,i),r(n,i));
            *this=move(r);
        }
        for(int n=z.a;n<=z.b;++n) for(int i=z.l;i<=z.h;++i) mac((*this)(n,i),z(n,i),c);
    }
};
A expand(const map<Den,Z>& raw,bool mid,int floor) {
    int n0=10000,n1=-1,hi=-10000;
    for(auto& [d,c]:raw) if(c!=0) {
        int n=d[0]+d[1]+d[2]+d[3];
        hi=max(hi,d[mid?3:0]);
        n0=min(n,n0); n1=max(n,n1);
    }
    if(n1<n0 || hi<floor) return {};
    A out(n0,n1,floor,hi);
    map<pair<int,int>,V> cache;
    for(auto& [d,c]:raw) if(c!=0) {
        auto [s,t,p,q]=d;
        int n=s+t+p+q,i=mid?q:s;
        Z cc=c;
        if(mid) {
            if(s+t<0) {
                check(cc%power(2,-s-t)==0,"midpoint scaling");
                cc>>=-s-t;
            } else cc<<=s+t;
        } else if(q%2) cc=-cc;
        V& f=cache[{mid?s:q,t}];
        if(f.empty()) {
            // Expansion of (1-r*z)^(-k) (1-z)^(-t) by its log derivative.
            const int r=mid?-1:2,k=mid?s:q;
            f.resize(hi-floor+1); f[0]=1;
            for(int j=1;j<=hi-floor;++j) {
                f[j]=((r+1)*(j-1)+k*r+t)*f[j-1];
                if(j>=2) mac(f[j],f[j-2],-r*(j-2+k+t));
                check(f[j]%j==0,"non-integral Laurent coefficient");
                f[j]/=j;
            }
        }
        for(int j=0;j<=i-floor;++j) mac(out(n,i-j),cc,f[j]);
    }
    out.trim();
    return out;
}
A diff(const A& s,int u) {
    if(s.empty()) return {};
    A r(s.a+1,s.b+1,s.l,s.h+(u!=0 && s.h!=0));
    for(int n=s.a;n<=s.b;++n) for(int i=s.l;i<=s.h;++i) {
        const Z& x=s(n,i);
        if(x==0) continue;
        mac(r(n+1,i),x,n-i);
        if(u && i) mac(r(n+1,i+1),x,u*i);
    }
    return r;
}
// Multiply table by 1/s or 1/t. Every row is a geometric series.
A inv(const A& z,bool y,bool mid,int floor=1) {
    if(z.empty()) return {};
    if(!mid && !y) {
        A t=z; ++t.a; ++t.b; ++t.l; ++t.h; return t;
    }
    A r(z.a+1,z.b+1,min(floor,z.l),z.h);
    for(int n=z.a;n<=z.b;++n) {
        Z h=0;
        for(int i=z.h;i>=r.l;--i) {
            if(!y) h=-h;
            if(i>=z.l) h+=z(n,i);
            r(n+1,i)=h;
            if(mid) r(n+1,i)*=2;
        }
    }
    return r;
}
// Multiply the density by G_i(coordinate), then contract tagged
// contributions with H_i evaluated at the appropriate Laplace variable.
array<A,3> coord(const A& z,int shift0,bool y,bool mid,int floor) {
    if(z.empty()) return {};
    const int u=y?(mid?-1:0):1;
    array<V,5> coeff;
    array<A,5> w;
    for(int k=0;k<5;++k) {
        coeff[k]=shift(G[k],shift0);
        int l=int(G[k].size())-1;
        w[k]=A(z.a,z.b+l,z.l,z.h+(u && z.h!=0 ? l:0));
    }
    A z0=z;
    for(int k=0;k<=40;++k) {
        for(int n=z0.a;n<=z0.b;++n) for(int i=z0.l;i<=z0.h;++i) {
            const Z& x=z0(n,i);
            if(x==0) continue;
            for(int j=0;j<5;++j) if(k<int(coeff[j].size())) mac(w[j](n,i),x,coeff[j][k]);
        }
        if(k<40) z0=diff(z0,u);
    }
    array<A,3> r;
    w[0].trim(floor); r[0]=move(w[0]);
    for(int k=0;k<2;++k) {
        A v;
        for(int j=9;j>=1;--j) {
            A h(w[1].a,w[1].b,w[1].l,w[1].h);
            for(int i=1;i<=4;++i) for(size_t a=0;a<h.v.size();++a)
                if(w[i].v[a]!=0) mac(h.v[a],w[i].v[a],H[k][i][j]);
            h.plus(v);
            v=inv(h,y,mid,floor);
        }
        v.trim(floor); r[k+1]=move(v);
    }
    return r;
}
using Tags=array<A,9>;
// Determine the pole orders from every nonzero rational term, before
// any series expansion. A factor of s+t is constant in both local charts.
int peak(const map<Den,Z>& raw,bool mid) {
    int h=0;
    for(const auto& [d,c]:raw) if(c!=0) h=max(h,d[mid?3:0]);
    return h;
}
int tag_extra(int k,bool mid) {
    if(mid) return (k/3?12:0)+(k%3?12:0);
    return k/3?21:0;
}
void check_table(const Tags& a,int unmarked,bool mid) {
    for(int j=0;j<9;++j) if(!a[j].empty())
        check(a[j].h<=unmarked+tag_extra(j,mid),"tagged pole bound violated");
}
int order(const Raw& raw,bool mid) {
    int h=0;
    for(const auto& [pt,row]:raw) h=max(h,peak(row,mid));
    return h+(mid?56:28);
}
Tags tagged(const map<Den,Z>& raw,Pt pt,bool mid,int floor) {
    int fx=mid && floor<=0 ? floor-40 : floor;
    int rawfloor=fx-(mid?0:9);
    if(rawfloor<=0) rawfloor-=40;
    auto z=expand(raw,mid,rawfloor);
    // Up to 40 derivatives per coordinate, followed by at most nine
    // divisions on the first axis. At the midpoint neither division raises
    // the order. Derivatives cannot move a nonpositive order past zero.
    const int h=peak(raw,mid);
    check(z.empty() || z.h<=h,"raw pole bound violated");
    check((mid && floor>0 && rawfloor<=1) ||
          rawfloor<=floor-(mid?80:49),"insufficient derivative depth");
    auto x=coord(z,pt.first,false,mid,fx);
    Tags r;
    for(int i=0;i<=2;++i) {
        auto y=coord(x[i],pt.second,true,mid,floor);
        for(int j=0;j<=2;++j) r[3*i+j]=move(y[j]);
    }
    check_table(r,h+(mid?56:28),mid);
    return r;
}

// Kronecker substitution with balanced digits, most significant sign
// stored in the ordinary GMP sign bit. No arithmetic modulo a word.
using Limb=mp_limb_t;
static_assert(GMP_NUMB_BITS==64);
Z pack(const A& t,int width,int stride) {
    check(t.width()<=width && !t.empty(),"bad pack dimensions");
    size_t count=size_t(t.b-t.a+1)*width*stride;
    Z z;
    auto w=mpz_limbs_write(z.get_mpz_t(),count);
    Limb borrow=0;
    for(int n=t.a;n<=t.b;++n) for(int k=0;k<width;++k) {
        Limb *u=w+(size_t(n-t.a)*width+k)*stride;
        const Z* val=k<t.width()?&t(n,t.l+k):nullptr;
        const int m=val?mpz_size(val->get_mpz_t()):0;
        check(m<=stride,"packing overflow");
        if(m) mpn_copyi(u,mpz_limbs_read(val->get_mpz_t()),m);
        if(m<stride) mpn_zero(u+m,stride-m);
        const bool neg=m && *val<0;
        if(neg) mpn_neg(u,u,stride);
        if(borrow) borrow=mpn_sub_1(u,u,stride,1);
        if(neg) borrow=1;
    }
    if(borrow) mpn_neg(w,w,count);
    mpz_limbs_finish(z.get_mpz_t(),borrow?-mp_size_t(count):mp_size_t(count));
    return z;
}
A unpack(const Z& value,int a,int b,int l,int h,int stride,int floor) {
    if(h<floor) return {};
    A out(a,b,max(l,floor),h);
    const size_t count=mpz_size(value.get_mpz_t());
    const Limb* w=mpz_limbs_read(value.get_mpz_t());
    vector<Limb> tmp(stride);
    Limb carry=0;
    size_t off=0;
    for(int n=a;n<=b;++n) for(int i=l;i<=h;++i,off+=stride) {
        int k=off<count?int(min(size_t(stride),count-off)):0;
        if(k==0 && !carry) continue;
        if(k) mpn_copyi(tmp.data(),w+off,k);
        if(k<stride) mpn_zero(tmp.data()+k,stride-k);
        if(carry) carry=mpn_add_1(tmp.data(),tmp.data(),stride,1);
        const bool neg=tmp.back()>>63;
        if(neg) { mpn_neg(tmp.data(),tmp.data(),stride); carry=1; }
        if(i<floor) continue;
        int j=stride;
        while(j && !tmp[j-1]) --j;
        if(j) {
            auto z=out(n,i).get_mpz_t();
            mpn_copyi(mpz_limbs_write(z,j),tmp.data(),j);
            mpz_limbs_finish(z,neg!=(value<0)?-j:j);
        }
    }
    check(off>=count && !carry,"unpacking overflow");
    out.trim();
    return out;
}
A times(const A& f,const A& g,int floor=-10000) {
    if(f.empty() || g.empty() || f.h+g.h<floor) return {};
    int w=f.width()+g.width()-1;
    // The number of products in a coefficient is at most min(|f|,|g|).
    int stride=(f.maxbit()+g.maxbit()+bits(Z(min(f.v.size(),g.v.size())))+2+63)/64;
    Z t=pack(f,w,stride);
    if(&f==&g) t*=t;
    else t*=pack(g,w,stride);
    return unpack(t,f.a+g.a,f.b+g.b,f.l+g.l,f.h+g.h,stride,floor);
}
A uni(const V& v) {
    A z(0,int(v.size())-1,0,0); z.v=v; return z;
}
V conv(const V& f,const V& g) {
    if(f.empty() || g.empty()) return {};
    if(f.size()*g.size()<3000) return mul(f,g);
    A t=times(uni(f),uni(g));
    if(t.empty()) return {};
    V res(size_t(t.b+1));
    for(int k=t.a;k<=t.b;++k) swap(res[k],t(k,0));
    return res;
}
const V& bpower(int k) {
    static thread_local map<int,V> cache;
    if(!cache.count(k)) {
        A v=uni(W[0][0]);
        int stride=(k*(v.maxbit()+bits(Z(v.v.size())))+2+63)/64;
        A t=unpack(power(pack(v,1,stride),k),0,v.b*k,0,0,stride,0);
        V r(t.b+1);
        for(int j=t.a;j<=t.b;++j) swap(r[j],t(j,0));
        cache[k]=move(r);
    }
    return cache[k];
}
using Coefs=array<array<V,10>,10>;
// A background factor W00^(m-2) is common. The remaining polynomial
// has one (respectively zero) extra profile on each as yet unmarked side.
const Coefs& bg(int m,int x,int y) {
    static thread_local map<tuple<int,int,int>,Coefs> cache;
    auto key=make_tuple(m,x,y);
    if(cache.count(key)) return cache.at(key);
    Coefs& v=cache[key];
    for(int i=0;i<=(x<0?0:4);++i) for(int j=0;j<=(y<0?0:4);++j) {
        V c=mul(W[i][j],W[0][0]);
        if(i || j) {
            if(i && j) add(c,mul(W[i][0],W[0][j]),m-1);
            c=scaled(c,m);
        }
        for(int a=(x<0?0:1);a<=(x<0?0:9);++a) for(int b=(y<0?0:1);b<=(y<0?0:9);++b) {
            Z d=1;
            if(x>=0) d*=H[x][i][a];
            if(y>=0) d*=H[y][j][b];
            add(v[a][b],c,d);
        }
    }
    // s^(-a) t^(-b) = (s^(1-a) t^(-b)+s^(-a) t^(1-b))/p
    for(int a=9;a>0;--a) for(int b=9;b>0;--b) if(!v[a][b].empty()) {
        V w=move(v[a][b]); w.insert(w.begin(),0);
        add(v[a-1][b],w); add(v[a][b-1],w);
    }
    return v;
}
constexpr int QF=320;
const Z qfactor=fact(QF);
V weights(int x) {
    V w(QF+2);
    w[1]=qfactor;
    for(int j=1;j<=QF;++j) w[j+1]=w[j]*x/j;
    return w;
}
V resq(const A& a,const V& w,int offset) {
    if(a.empty() || a.h+offset<1) return {};
    check(a.h+offset<=QF+1,"q degree overflow");
    V r(a.b+1+offset);
    for(int n=a.a;n<=a.b;++n)
        for(int i=max(a.l,1-offset);i<=a.h;++i) {
            if(a(n,i)==0 || w[i+offset]==0) continue;
            check(i<=n,"negative p order");
            mac(r[n-i],a(n,i),w[i+offset]);
        }
    return r;
}
void contract(V& result,const A& a,int m,int x,int y,bool mid,const V& w) {
    if(a.empty()) return;
    const Coefs& c=bg(m,x,y);
    if(x<0 && y<0) {
        add(result,conv(resq(a,w,0),c[0][0]));
        return;
    }
    for(int axis=0;axis<2;++axis) {
        if((axis?y:x)<0) continue;
        A z=a;
        for(int k=1;k<=9;++k) {
            int offset=0;
            if(!axis && !mid) offset=k;
            else { z=inv(z,axis,mid); z.trim(1); }
            const V& u=axis?c[0][k]:c[k][0];
            add(result,conv(resq(z,w,offset),u));
        }
    }
}
V residue(const Tags& tags,int m,int x,int y,bool mid,int D) {
    V ans;
    const V w=weights(D);
    contract(ans,tags[0],m,x,y,mid,w);
    contract(ans,tags[3*(x+1)],m,-1,y,mid,w);
    contract(ans,tags[y+1],m,x,-1,mid,w);
    contract(ans,tags[3*(x+1)+y+1],m,-1,-1,mid,w);
    return ans;
}
mpq_class resp(const V& a,int y,int m) {
    if(a.empty()) return 0;
    V v=conv(a,bpower(m-2));
    if(v.empty()) return 0;
    check(v[0]==0,"nonpositive p order");
    Z den=1,num=v.back();
    for(int k=int(v.size())-2;k>=1;--k) {
        num*=y; den*=k; mac(num,v[k],den);
    }
    mpq_class r(num,den*qfactor);
    r.canonicalize();
    return r;
}
using Q=mpq_class;
void printq(const Q& v) {
    Z scale=power(10,16),z;
    Z num=v.get_num()*scale;
    mpz_fdiv_q(z.get_mpz_t(),num.get_mpz_t(),v.get_den_mpz_t());
    cout<<"["<<z<<", "<<(z+1)<<"] / 10^16"<<endl;
}
struct Eval {
    int m;
    map<tuple<int,int,int>,V> acc;
    explicit Eval(int m):m(m) {}
    void feed(const Tags& r,Pt pt,bool mid) {
        for(int x=0;x<2;++x) for(int y=0;y<2;++y) {
            int X=cut[x]-pt.first,Y=cut[y]-pt.second;
            if(X<Y || (mid?X+Y<=0:Y<=0)) continue;
            if(mid) {
                if(x==1 && y==0) continue;
                add(acc[{x,y,(X+Y)/2}],residue(r,m,x,y,true,(X-Y)/2),1);
            } else {
                if(x==1 && y==0 && X==Y) continue;
                add(acc[{min(x,y),max(x,y),Y}],residue(r,m,x,y,false,X-Y),
                    (x==y && X!=Y)?4:2);
            }
        }
    }
    array<Q,3> finish(const Z& extra) {
        array<Q,3> out{};
        const Z den=power(dg,98)*power(125,49+(49-m))*2*extra;
        for(auto& [key,v]:acc) {
            auto [x,y,t]=key;
            out[x+y]+=resp(v,t,m)/(den*dh[x]*dh[y]);
        }
        return out;
    }
};

// The tags form the product of two square-zero marker algebras.
// A contraction chooses one term in each variable, at any of the sites.
A slice(const A& a,int floor) {
    if(a.empty() || a.h<floor) return {};
    int l=max(floor,a.l);
    A r(a.a,a.b,l,a.h);
    for(int n=a.a;n<=a.b;++n) for(int i=l;i<=a.h;++i) r(n,i)=a(n,i);
    r.trim();
    return r;
}
A product(const A& x,const A& y,int floor) {
    if(x.empty() || y.empty() || x.h+y.h<floor) return {};
    if(&x==&y && x.l<floor-y.h) {
        A f=slice(x,floor-y.h);
        return times(f,f,floor);
    }
    A f,g;
    if(x.l<floor-y.h) f=slice(x,floor-y.h);
    if(y.l<floor-x.h) g=slice(y,floor-x.h);
    return times(x.l<floor-y.h ? f:x, y.l<floor-x.h ? g:y, floor);
}
void combine(Tags& out,const Tags& x,const Tags& y,int floor,int factor=1) {
    for(int i=0;i<9;++i) for(int j=(&x==&y?i:0);j<9;++j) {
        if((i/3 && j/3) || (i%3 && j%3)) continue;
        int z=i+j;
        A t=product(x[i],y[j],floor);
        if(!t.empty()) out[z].plus(t,factor*((&x==&y && i!=j)?2:1));
    }
}
bool relevant(Pt z,bool mid) {
    if(z.first>z.second+14) return false;
    return mid ? z.first+z.second<264 : z.second<132;
}
Pt operator+(Pt a,Pt b) { return {a.first+b.first,a.second+b.second}; }

struct Kernel { Raw raw;Z den; };
Kernel k1(int k) { return {one(k),db[k]}; }
Kernel k2(int x,int y) {
    Raw r=two(x,y);
    Z d=125*mult*db[x]*db[y];
    if(x!=y) {
        for(auto& [pt,m]:two(y,x)) for(auto& [key,v]:m) r[pt][key]+=v;
        d*=2;
    }
    return {move(r),d};
}
using Result=array<Q,3>;
Result pairval(const Kernel& a,const Kernel& b) {
    Eval e(47);
    for(bool mid:{false,true}) {
        const int floor=mid?1:-8;
        const int ha=order(a.raw,mid),hb=order(b.raw,mid);
        const int limit=mid?24:21;
        check(ha<=(mid?59:62) && hb<=(mid?59:62),"unexpected kernel order");
        map<Pt,Tags> L,R;
        auto& R2= &a==&b?L:R;
        map<Pt,vector<pair<Pt,Pt>>> tasks;
        for(auto& [p,x]:a.raw) for(auto& [q,y]:b.raw) {
            if((&a==&b && p>q) || !relevant(p+q,mid)) continue;
            tasks[p+q].emplace_back(p,q);
        }
        for(auto& [pt,pairs]:tasks) {
            Tags out;
            for(auto [p,q]:pairs) {
                if(!L.count(p)) L[p]=tagged(a.raw.at(p),p,mid,floor-hb-limit);
                if(!R2.count(q)) R2[q]=tagged(b.raw.at(q),q,mid,floor-ha-limit);
                combine(out,L.at(p),R2.at(q),floor,(&a==&b && p!=q)?2:1);
            }

            check_table(out,ha+hb,mid);
            e.feed(out,pt,mid);
        }
    }
    return e.finish(a.den*b.den);
}
Q combo(const Result& r,int w) { return w*(2*r[0]-2*r[1]+r[2]); }

// Specialization of the last two branches to the three translations
// of a single high probe. For a fixed count of each translation the
// multinomial coefficient accounts for the possible site orderings.
int multiplicity(int a,int b,int n) {
    int v=1;
    for(int i=1;i<=a;++i) v=v*(n-i+1)/i;
    int w=1;
    for(int i=1;i<=b;++i) w=w*(n-a-i+1)/i;
    return v*w;
}
Kernel outer3() {
    Kernel u=k1(0),v=k2(1,1);
    // Use a common multiple even when the two denominators have
    // different cutoff factors.
    Z d=lcm(u.den,v.den);
    for(auto& [p,terms]:v.raw) for(auto& [key,c]:terms) c*=d/v.den;
    for(auto& [p,terms]:u.raw) for(auto& [key,c]:terms) v.raw[p][key]+=c*(d/u.den);
    v.den=d;
    return v;
}
void final_product(Eval& e,Pt pt,bool mid,const Tags& x,const Tags& y,int factor) {
    for(int k=0;k<9;++k) {
        Tags out;
        int floor=(mid || k/3)?1:-8;
        for(int i=0;i<=k;++i) {
            const int j=k-i;
            if(&x==&y && i>j) continue;
            if((i/3 && j/3) || (i%3 && j%3)) continue;
            A z=product(x[i],y[j],floor);
            if(!z.empty()) out[k].plus(z,factor*((&x==&y && i!=j)?2:1));
        }
        if(!out[k].empty()) e.feed(out,pt,mid);
    }
}
pair<Result,Result> higher(bool mid) {
    Kernel h=k1(1),v=outer3();
    Eval e3(46),e4(45);
    {
        const int single_order=order(h.raw,mid), outer_order=order(v.raw,mid);
        const int limit=mid?24:21;
        check(single_order<=(mid?57:45) && outer_order<=(mid?59:62),
              "unexpected kernel order in triple or quadruple");
        const int paired_order=max(2*single_order,outer_order);
        const int f2=1-paired_order-limit;
        const int f1=f2-single_order;
        check(f1+single_order+paired_order+limit<=1 &&
              f2+paired_order+limit<=1,"insufficient product depth");
        map<Pt,Tags> pairs;
        {
            map<Pt,Tags> sites;
            for(auto& [p,r]:h.raw) sites[p]=tagged(r,p,mid,f1);
            for(auto& [p,x]:sites) for(auto& [q,y]:sites) if(p<=q) {
                auto pt=p+q;
                check(!pairs.count(pt),"translation collision");
                combine(pairs[pt],x,y,f2);
                check_table(pairs[pt],2*single_order,mid);
            }
        }
        // Both computations only read the shared pair tables.
        const auto& shared=pairs;
        auto fourth=async(launch::async,[&]() {
            for(int a=0;a<=2;++a) for(int b=a;b<=4-a;++b) {
                Pt z={48*a,48*b};
                if(!relevant(z,mid)) continue;
                Pt p={48*(a/2),48*(b/2)};
                if(a%2 && b%2) p.first+=48;
                Pt q={z.first-p.first,z.second-p.second};
                final_product(e4,z,mid,shared.at(p),shared.at(q),multiplicity(a,b,4));
            }
        });
        for(auto& [p,rr]:v.raw) {
            Tags r=tagged(rr,p,mid,f2);
            check_table(r,outer_order,mid);
            for(auto& [q,t]:shared) {
                Pt z=p+q;
                if(!relevant(z,mid)) continue;
                final_product(e3,z,mid,r,t,multiplicity(q.first/48,q.second/48,2));
            }
        }
        fourth.get();
    }
    return {e3.finish(h.den*h.den*v.den),e4.finish(power(h.den,4))};
}

// Small exact checks for the arithmetic and for both pole orientations.
void controls() {
    for(int i=1;i<20;++i) {
        A x(0,2,-1,1), y(0,2,-1,1);
        x.v={i,-3,0,-19,2,-7,i%5-2,0,0};
        y.v={0,2,-2,0,i%4-1,-129,0,1,-77};
        for(int j=0;j<9;++j) {
            x.v[j]<<=(i*j+13);
            y.v[j]<<=(3*i*(8-j));
        }
        A t=times(x,y);
        for(int n=0;n<=4;++n) for(int j=-2;j<=2;++j) {
            Z z=0;
            for(int k=max(0,n-2);k<=min(2,n);++k)
                for(int l=max(-1,j-1);l<=min(1,j+1);++l)
                    mac(z,x(k,l),y(n-k,j-l));
            check(z==((n<=t.b && n>=t.a && j>=t.l && j<=t.h)?t(n,j):Z(0)),
                  "Kronecker check failed");
        }
    }
    for(int k=0;k<=1;++k) {
        // Rectangle integral of (b(|x-y|)+b(x+y))/2 on [0,132] x [0,118].
        const int c=k?48:96;
        Q exact=0,computed=0;
        for(int i=0;i<int(P[k].size());++i) {
            Q u=Q(power(c,i+1)-power(14,i+1))/(i+1);
            Q v=Q(power(c,i+2)-power(14,i+2))/(i+2);
            exact+=P[k][i]*(118*Q(power(c,i+1))/(i+1)+(14*u-v)/2);
        }
        Raw r=one(k);
        for(auto& [pt,terms]:r) {
            int x=132-pt.first, y=118-pt.second;
            for(bool mid:{false,true}) {
                if(mid && x<y) continue;
                auto& table=x>=y?terms:r.at({pt.second,pt.first});
                A z=expand(table,mid,mid?1:0);
                z=inv(inv(z,false,mid),true,mid);
                V v=resq(z,weights(abs(x-y)/(mid?2:1)),0);
                int t=mid?(x+y)/2:min(x,y);
                for(int j=1;j<int(v.size());++j)
                    computed+=Q(v[j]*power(t,j-1))/(qfactor*fact(j-1)*(mid?2:1));
            }
        }
        check(exact==computed,"one-probe rectangle check failed");
        for(int j=k;j<=1;++j) {
            // The constant in the two-probe density at (0,0) is the
            // integral of the band product on the common support.
            V prod=mul(P[k],P[j]);
            Z expected=0;
            for(int a=1;a<=int(prod.size());++a)
                expected+=prod[a-1]*power(j?48:96,a)*(mult/a);
            Raw rr=two(k,j);
            A t=expand(rr.at({0,0}),false,1);
            check(t.a==2 && t.l==1 && t(2,1)==expected,"two-probe origin check failed");
            check(expand(rr.at({0,0}),true,1).empty(),"spurious origin pole");
        }
    }
    cout<<"PASS arithmetic and integral controls"<<endl;
}
Result single(const Kernel& k) {
    Eval e(48);
    for(bool mid:{false,true}) for(auto& [p,r]:k.raw) if(relevant(p,mid))
        e.feed(tagged(r,p,mid,mid?1:-8),p,mid);
    return e.finish(k.den);
}

// The product of two marginal fibers uses 48 common coordinates
// and a free pair of independent coordinates with density 1.
Q marginal_value() {
    Kernel fiber;
    fiber.raw[{0,0}][{1,1,0,0}]=1; // 1/(st)
    fiber.den=1;
    const Result r=single(fiber);
    return 49*(2*r[1]-r[2]);
}
Q base_value(const Q& c) {
    Eval e(49);
    Tags id;
    id[0]=uni({1});
    e.feed(id,{0,0},false);
    auto b=e.finish(1);
    return (1-2*c+2*c*c)*b[0]+(2*c-2*c*c)*b[1]+c*c*b[2];
}

// An affine instance of the complete site/mark/contraction pipeline.
// check_slices.py integrates the corresponding four-ray convolution
// directly on the two slabs and compares all 24 profile pairs.
void rawout(const string& name, const Kernel& a) {
    for(auto& [p,t]:a.raw) for(auto& [k,w]:t) if(w!=0){
        Q v(w,a.den);v.canonicalize();
        cout<<"RAW "<<name<<" "<<p.first<<" "<<p.second;
        for(int u:k)cout<<" "<<u;
        cout<<" "<<v<<endl;
    }
}
void emitcheck(const string& name, int r, const Result& v){
    for(int z=0;z<3;++z){
        Q val=v[z]*power(dg,98)*dh[z/2]*dh[(z+1)/2]*power(125,49+r);
        cout<<"TEST "<<name<<" "<<z<<" "<<val<<endl;
    }
}
void affine_example(){
    for(int i=0;i<2;++i)P[i]=V{db[i]};
    G[0]={1};
    for(int i=1;i<=4;++i)G[i]={i+1, (i%2?1:-1)*i};
    for(int i=0;i<=4;++i)for(int j=0;j<=4;++j)W[i][j]=transform(mul(G[i],G[j]));
    for(int k=0;k<=1;++k)for(int i=0;i<5;++i){
        V v(9);v[6]=(k+2)*(i+2)-11; v[7]=i*i-5*k-3;
        H[k][i]=transform(v);
    }
    auto l=k1(0),h=k1(1),ll=k2(0,0),lh=k2(0,1),hh=k2(1,1);
    rawout("L",l);rawout("H",h);rawout("D",ll);rawout("M",lh);rawout("B",hh);
    emitcheck("L",1,single(l));emitcheck("D",1,single(ll));
    emitcheck("LL",2,pairval(l,l));emitcheck("HH",2,pairval(h,h));
    emitcheck("BB",2,pairval(hh,hh));emitcheck("MH",2,pairval(lh,h));
    auto [a,b]=higher(false);auto [c,d]=higher(true);
    for(int i=0;i<3;++i){a[i]+=c[i];b[i]+=d[i];}
    emitcheck("LHH+BHH",3,a);emitcheck("HHHH",4,b);
}


void save_kernel(ostream& file,const Kernel& k) {
    size_t n=0;
    for(auto& [p,row]:k.raw)for(auto& [idx,v]:row)if(v!=0)++n;
    file<<k.den<<" "<<n<<"\n";
    for(auto& [p,row]:k.raw)for(auto& [idx,v]:row)if(v!=0){
        file<<p.first<<" "<<p.second;
        for(int i:idx)file<<" "<<i;
        file<<" "<<v<<"\n";
    }
}

int main(int argc,char** argv) try {
    if(argc==2 && string(argv[1])=="--affine-example") {
        affine_example();
        return 0;
    }
    check(argc==2 || argc==3 || (argc==4 && string(argv[2])=="--save"),
          "usage: verify_active_tree data [--small-control|--false-v0|--false-J|--save file]");
    string mode=argc==3?argv[2]:"";
    check(mode.empty() || mode=="--small-control" || mode=="--false-v0" || mode=="--false-J","unknown option");
    ifstream in(argv[1]);
    read_witness(in);
    controls();
    Q c(star,dy);
    c.canonicalize();
    const Q v0=base_value(c);
    cout<<"v0_49 ";printq(v0);
    const Q v0_lo=Q(104441498)/100000000, v0_hi=Q(104441537)/100000000;
    const Q upper=mode=="--false-v0"?Q(104441500)/100000000:v0_hi;
    check(v0_lo<=v0 && v0<=upper,"background interval rejected");
    const Q J=marginal_value(), J_min=Q(39576576)/10000000;
    cout<<"J49 ";printq(J);
    check((mode=="--false-J"?Q(39576577)/10000000:J_min)<=J,"numerator rejected");
    if(mode=="--small-control") return 0;

    auto axis=async(launch::async,higher,false);
    auto middle=async(launch::async,higher,true);
    const Kernel l=k1(0),h=k1(1),hh=k2(1,1);
    const Q v1ll=combo(single(k2(0,0)),49);
    cout<<"v1ll_49 ";printq(v1ll);
    auto a=single(l);
    Q vL=49*((-2+4*c)*a[0]+(2-4*c)*a[1]+2*c*a[2]);
    vL+=combo(pairval(l,l),2352);
    cout<<"vL_49 ";printq(vL);
    const Q v2lh=combo(pairval(k2(0,1),h),4704);
    cout<<"v2lh_49 ";printq(v2lh);
    const Q v2hh=combo(pairval(hh,hh),1176);
    cout<<"v2hh_49 ";printq(v2hh);
    auto b=pairval(h,h);
    const Q v2h=2352*((-1+2*c)*b[0]+(1-2*c)*b[1]+c*b[2]);
    auto [r3,r4]=axis.get();
    auto [s3,s4]=middle.get();
    for(int k=0;k<3;++k) { r3[k]+=s3[k]; r4[k]+=s4[k]; }
    const Q v3=combo(r3,110544);
    const Q v4=v2h+combo(r4,1271256);
    cout<<"v3_49 ";printq(v3);
    cout<<"v4_2h_49 ";printq(v4);
    const Q active=v1ll+v2hh+vL+v2lh+v3+v4;
    const Q I=v0+active;
    const Q target=-Q(5547632)/100000000;
    cout<<"vActive49 ";printq(active);
    cout<<"I49 ";printq(I);
    cout<<"slack in active upper bound ";printq(target-active);
    check(-v0_lo<active && active<target,"active interval rejected");
    check(0<I && I<v0_hi+target && Q(25000,6247)*(v0_hi+target)<J_min,"strict ratio check failed");
    cout<<"J_min/I49 ";printq(J_min/I);
    cout<<"J49/I49 ";printq(J/I);
    if(argc==4) {
        ofstream file(argv[3]);
        for(const auto& v:{v0,J,v1ll,vL,v2lh,v2hh,v3,v4}) file<<v<<"\n";
        for(const auto& k:{l,h,k2(0,0),k2(0,1),hh}) save_kernel(file,k);
        file.close();
        check(bool(file),"failed to save exact results");
    }
    cout<<"PASS Denom49ActiveTreeCert in "<<elapsed()<<" seconds"<<endl;
    return 0;
} catch(const exception& e) {
    cerr<<e.what()<<endl;
    return 2;
}
