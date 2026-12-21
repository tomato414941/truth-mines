"""Validated enclosure of the clamped five-state trajectory on its compact core.

All acceptance tests use outward-rounded balls. Taylor data are proposals only.
See README for the error comparison, smooth cutoff estimates and profile bounds.
"""
import argparse
import sys
from math import comb
from flint import arb as R, arb_series as Jet, ctx

N = 9
ctx.prec = 160
ctx.cap = N + 1
Z = R(0)
O = R(1)
I = range(5)

def check(ok, label):
    if not ok:
        raise ValueError(label)

class Refine(Exception):
    pass

def hull(a,b):
    return R(a).union(R(b))

def sym(r):
    return R(0, R(r).abs_upper())

def mode(t):
    if t<=0:
        return 'zero'
    if t>=1:
        return 'one'
    if 50*t<=1:
        return 'left'
    if 50*(1-t)<=1:
        return 'right'
    if not (t > 0 and t < 1):
        raise Refine("transition")
    return 'analytic'

def cut(x, how, jac=False):
    # The branch is chosen for the WHOLE evaluation interval. At a collar
    # the value may be frozen at an arbitrary unknown constant for the
    # pointwise Taylor defect bound. The Jacobian needs its slope too.
    if how in ('zero','one'):
        return Jet([int(how=='one')], prec=x.prec)
    if how in ('left','right'):
        base=Z if how=='left' else O
        return Jet([base+sym(R("1e-20")),x[1]*sym(R("1e-16")) if jac else Z],prec=x.prec)
    if not (x[0]>0 and x[0]<1):
        raise Refine("transition")
    e=(-1/x).exp()
    f=(-1/(1-x)).exp()
    if not (e[0]+f[0]>0):
        raise Refine("transition denominator")
    return e/(e+f)

def args(t,b):
    return ((-20*b-22)/7,(-20*b-35)/9,(-50*t-7)/4,(20*b-30)/9)

def ode(t,y,jac=False,modes=None):
    r,p,d,q,b=y
    a=args(t,b)
    if modes is None:
        modes=[mode(v[0]) for v in a]
    g,wo,ti,wi=(cut(v,m,jac) for v,m in zip(a,modes))
    s=g*(-9*b/5+wo*(36+115*b)/25)+ti*(65+wi*(7-140*b))/50
    b2=b*b
    s2=s*s
    v=q+d
    j=2*b2*q*v-s2*v*v/2
    a=(4*b2-s2-1)*q/4+(b2-s2/2)*d
    return (p,(1-p*p)/(2*r)+r*j/4,d/r*((-2*b2+s2/2-R(3)/2)*p+3*b),
            ((2*a-q)*p-b*d)/r,((2*b2*b-b*s2/2-3*b/2)*p-b2-s2/2-2*s-O/2)/r)

def approx(x,h,y):
    # Taylor approximation in the normalized coordinate u in [0,1].
    c=[[v.mid()] for v in y]
    for j in range(1,N+1):
        vals=ode(Jet([x,h],prec=j),[Jet(a,prec=j) for a in c])
        for i in I:
            c[i].append((h*vals[i][j-1]/j).mid())
    return c

def poly(c,u):
    a=c[-1]
    for b in reversed(c[:-1]):
        a=b+a*u
    return a

def shifted(c):
    # Coefficients of P(u + z) in z at an arbitrary u in [0,1].
    return Jet([poly([comb(j,k)*c[j] for j in range(k,N+1)],hull(0,1))
                for k in range(N+1)])

def residual(x,h,c,p):
    ti=Jet([x+h*hull(0,1),h])
    modes=[mode(v[0]) for v in args(ti,p[4])]
    f0=ode(Jet([x,h]),[Jet(a) for a in c],modes=modes)
    fi=ode(ti,p,modes=modes)
    res=[]
    for i in I:
        check(min(f0[i].prec,fi[i].prec)>N, "jet truncated")
        v=(h*fi[i][N]).abs_upper()
        for j in range(N):
            v+=((j+1)*c[i][j+1]-h*f0[i][j]).abs_upper()
        res.append(v.upper())
    return res

def jacobian(t,h,tube):
    # Columns of d(h*F)/dy, including the sign of the integration step.
    cols=[]
    for j in I:
        z=[Jet([tube[i],int(i==j)],prec=2) for i in I]
        vals=ode(Jet([t],prec=2),z,True)
        check(all(v.prec>=2 for v in vals),"missing slope")
        cols.append([h*v[1] for v in vals])
    return [[cols[j][i] for j in I] for i in I]

def step(x,b,y):
    h=b-x
    c=approx(x,h,y)
    p=[shifted(a) for a in c]
    if not p[0][0]>0:
        raise Refine("radius")
    res=residual(x,h,c,p)
    start=[(y[i]-c[i][0]).abs_upper() for i in I]
    w=[R("1.0625")*(a+r+R("1e-32")) for a,r in zip(start,res)]
    t=hull(x,b)
    check(all(r.is_finite() for r in res), "nonfinite residual")
    for attempt in range(14):
        tube=[p[i][0]+sym(w[i]) for i in I]
        if not (tube[0]>=R("7/50") and all(abs(v)<=k for v,k in zip(tube[1:],(4,15,30,10)))):
            raise Refine("core")
        J=jacobian(t,h,tube)
        check(all(v.is_finite() for row in J for v in row),"nonfinite Jacobian")
        end=[]
        for i in I:
            D=J[i][i].upper()
            U=res[i]+sum(J[i][j].abs_upper()*w[j] for j in I if j!=i)
            e=D.exp()
            phi=(e-1)/D if not D.is_zero() else O
            end.append((e*start[i]+phi*U).upper())
        check(all(v.is_finite() for v in end), "nonfinite propagation")
        if all(start[i]<w[i] and end[i]<w[i] for i in I):
            out=[sum(c[i])+sym(end[i]) for i in I]
            return out,tube,c,w,res
        w=[w[i].max(R("1.0625")*end[i]).upper() for i in I]
    raise Refine("tube")

def between(x,a,b):
    return R(a)<=x and x<=R(b)

def endpoint(y,sign,outer_limit):
    r,p,d,q,b=y
    m2=r*(1-p*p+r*r*(q+d/3)**2/4)
    check(r>R("9/2" if sign==1 else "23/10"), "entry radius")
    check(R("9/10")<sign*p<1,"entry speed")
    check(R("-59/20")<sign*b<R("-9/4"),"entry control")
    check(abs(r**4*d)<R("1/1000"),"entry anisotropy")
    check(abs(r**3*q)<(11 if sign==1 else 1),"entry trace")
    check(m2+1/(10000*r)<(outer_limit if sign==1 else R("2/5")),"entry mass")
    print("entry",sign,*[v.str(10) for v in (r,sign*p,sign*b,r**4*d,r**3*q,m2+1/(10000*r))])

def shoot(y,x):
    r,p,d,q,b=y
    g=2*p*r+r*r*q
    beta=r*r*d
    l,m=(-437,910) if x==-410000 else (-341,922)
    check(between(100000*g,l,l+2) and between(100000*beta,m,m+2),"shooting")
    print("shoot",x,g.str(10),beta.str(10))

def tube_checks(a,b,v):
    # Integer endpoints in millionths. All query endpoints are mandatory cuts.
    r,p,d,q,k=v
    if -400000<=a:
        if not 2*p/r+q+d.min(0)>=R("1/50"):
            raise Refine("sphere")
    if -419000<=a and b<=-395000:
        bounds=[(387,405),(-700,-630),(49,75),(3050,3660),(2340,2560)]
        if not all(between(1000*t,l,h) for t,(l,h) in zip(v,bounds)):
            raise Refine("shell")
    if -411000<=a and b<=-407000:
        if not between(1000*r,395,399):
            raise Refine("band")

def enclose(sign,outer_limit):
    y=[R("3/20"),Z,R(5),R(15),R("-1/2")]
    count=0
    profile=[]
    def move(a,b):
        nonlocal count,y
        x=R(sign*a)/1000000
        t=R(sign*b)/1000000
        left,right=sorted((sign*a,sign*b))
        try:
            o,tube,c,w,res=step(x,t,y)
            if any(r>R("1e-15") for r in res):
                raise Refine("defect")
            tube_checks(left,right,tube)
        except Refine as e:
            if b-a<2:
                raise ValueError(("refinement limit",sign,a,b,e))
            m=(a+b)//2
            move(a,m)
            move(m,b)
            return
        if -411000<=left and right<=-400000:
            profile.append((left,right,c,w))
        y=o
        count+=1
    a=0
    cuts=[50000,100000,140000,220000,275000,350000,395000,400000,407000,409000,410000,411000,419000,500000,700000,1000000,1500000,2000000,2500000,3000000] if sign==-1 else [50000,100000,110000,120000,130000,140000,150000,160000,200000,250000,300000,400000,500000,750000,1000000,1500000,2000000,2500000,3000000,3500000]
    for b in cuts:
        move(a,b)
        a=b
        if sign*b in (-410000,-409000):
            shoot(y,sign*b)
    print("accepted segments",sign,count,flush=True)
    endpoint(y,sign,outer_limit)
    return profile

def graph(y,u,v):
    r,p,d,q,b=y
    s=(36-70*b)/25
    a2=(s*s-4*b*b-1)/4
    a0=(-a2-O/2)*q+(b*b-s*s/2)*d
    z=(1-u*u)*v*v/(r*r)
    c=(q+s*d+(d-s*d)*u*u)/2
    a=a0+a2*d*u*u
    tr=q+d*u*u+(z*(a-c)-2*(1-u*u)*u*v*b*d/r)/(1+z)
    w=(1+z).sqrt()
    g=(2+3*z)*p*r+u*v*z+r*r*w*w*w*tr
    return g,tr

def local_state(entry,x):
    a,b,c,w=entry
    z=(b-1000000*x)/(b-a)
    return [poly(k,z)+sym(err) for k,err in zip(c,w)]

def band(prof):
    lo,hi,vd,lower=O,O,Z,R(100)
    for entry in prof:
        a,b,_,_=entry
        for i in range(32):
            t=hull(R(32*a+i*(b-a))/32000000,R(32*a+(i+1)*(b-a))/32000000)
            y=local_state(entry,t)
            yy=[Jet([s],prec=2) for s in y]
            dy=ode(Jet([t],prec=2),yy)
            y1=[Jet([s,d[0]],prec=2) for s,d in zip(y,dy)]
            for j in range(-16,16):
                u=hull(R(j)*9/128,R(j+1)*9/128)
                v=sym(R("1/250"))
                g,tr=graph(y1,u,v)
                w,_=graph(yy,u,Jet([v,1],prec=2))
                check(g.prec>=2 and w.prec>=2 and tr.prec>=1, "profile jet truncated")
                lower=tr[0].lower().min(lower)
                if b<=-407000:
                    check(abs(g[1]-1)<R("4/25"),"radial slope")
                    check(abs(w[1])<R("17/100"),"tilt slope")
                    hi=g[1].upper().max(hi)
                    lo=g[1].lower().min(lo)
                    vd=w[1].abs_upper().max(vd)
                check(g[1]>0 and tr[0]>0,"shifted barrier")
    print("range",lo,hi,vd,lower,flush=True)

def approx_polynomial(u):
    z=u*u
    f=(-408252279+z*(-1342443+z*(20443-369*z)))/1000000000
    v=u*(-2684886+z*(81772-2214*z))/1000000000
    a=(-2684886+z*(245316-11070*z))/1000000000
    return f,v,(1-z)*a-2*u*v

def profile_error(prof,bad_proposal):
    top=Z
    for i in range(16384):
        u=hull(R(9*i)/131072,R(9*(i+1))/131072)
        x,v,h=approx_polynomial(u)
        if bad_proposal:
            x+=R("1/10000")
        check(between(x,"-0.4102","-0.4078") and abs(v)<R(".0035"),"proposal outside")
        hits=0
        for entry in prof:
            a,b,_,_=entry
            if 1000000*x<a or 1000000*x>b:
                continue
            hits+=1
            y=local_state(entry,x)
            g,_=graph(y,u,v)
            check(abs(g-h)<=R("1/250000"),"MOTS residual")
            top=top.max((g-h).abs_upper())
        check(hits>0,"coverage")
    print("error",top,flush=True)


def verify():
    parser=argparse.ArgumentParser()
    parser.add_argument("--tamper-mass",action="store_true")
    parser.add_argument("--tamper-profile",action="store_true")
    opts=parser.parse_args()
    limit=R("96/250" if opts.tamper_mass else "97/250")
    # Check the small collar inequalities used in cut(). See README.
    check((-R(48)).exp()<R("1e-20") and 2504*(-R(48)).exp()<R("1e-16"),"collar")
    if opts.tamper_mass:
        enclose(1,limit)
    p=enclose(-1,limit)
    band(p)
    profile_error(p,opts.tamper_profile)
    if not opts.tamper_mass:
        enclose(1,limit)
    print("Certified compact trajectory, tail entries, spherical barrier and graph bounds.")

if __name__=='__main__':
    try:
        verify()
    except ValueError as exc:
        print("Verification failed:",exc,file=sys.stderr)
        sys.exit(1)
