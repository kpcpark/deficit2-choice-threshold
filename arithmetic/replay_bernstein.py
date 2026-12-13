"""Verificare numai cu întregi și fracții. Niciun calcul în virgulă mobilă."""
from fractions import Fraction as Q
from functools import lru_cache
import json

D=10**7
HI=10**19

def ceil(a,b):
    return -((-a)//b)

@lru_cache(None)
def exp_scaled(z):
    # Independent alternating Taylor enclosure for exp(-|z|/D).
    if z>0:
        l,u=exp_scaled(-z)
        return HI*HI//u,ceil(HI*HI,l)
    x=-z
    assert 0<=x<=4*D
    l=u=tl=tu=HI
    for k in range(1,29):
        tl=tl*x//(D*k)
        tu=ceil(tu*x,D*k)
        if k%2:
            l-=tu; u-=tl
        else:
            l+=tl; u+=tu
    return l-ceil(tu*x,D*29),u

def exp_l(t):
    t=Q(t)
    z=t.numerator*D//t.denominator
    return exp_scaled(z)[0]*D//HI

def exp_u(t):
    t=Q(t)
    z=ceil(t.numerator*D,t.denominator)
    return ceil(exp_scaled(z)[1]*D,HI)

def qmin(A,B,C,i,j,d):
    # Degree-2 Bernstein enclosure on two subintervals.
    # No vertex calculation. Exact inner control coefficient uses polar form.
    cuts=(2*i,i+j,2*j); d*=2
    lows=[]
    def polar(a,b):
        return A*a*b+B*(d-a)*(d-b)-C*(a*(d-b)+b*(d-a))
    for L,U in zip(cuts,cuts[1:]):
        lows.append(min(polar(L,L),polar(L,U),polar(U,U))//(d*d*D*D))
    return min(lows)

a0=Q(16,25)
delta=Q(3,4)
def bound(L,U,ratios=18):
    assert 0<=L<=U<=delta
    # -log(1-z) <= z*G, z <= U.
    G=sum((U**j/Q(j+1) for j in range(16)),Q(0))+U**16/(17*(1-U))
    base=min(exp_l(-G),int(a0*exp_l(-a0*G)))
    T=(U/(2-U))**2; Btheta=(2-L)*U/(2-U)**2
    n=exp_l(-Btheta*(1+T/(2*(1-T))))
    best=D
    d=2*ratios
    for i in range(ratios):
        r=Q(i,d); R=Q(i+1,d)
        XL=base*exp_l(G*L*r)//D
        XU=exp_u(U*R-1)
        YL=base*exp_l(G*L*(1-R))//D
        YU=exp_u(U*(1-r)-1)
        assert 0<XL<=XU<D and 0<YL<=YU<D
        for X in (XL,XU):
            for Y in (YL,YU):
                A=X*(D-Y)*D; B=Y*(D-X)*D; C=(D-n)*X*Y
                best=min(best,qmin(A,B,C,i,i+1,d))
    return Q(best,4*D)

def tree(lo,families,boxes=40,gens=9):
    assert 0<lo<delta
    best=Q(1)
    for i in range(boxes):
        L=lo+(delta-lo)*Q(i,boxes)
        U=lo+(delta-lo)*Q(i+1,boxes)
        total=Q(0)
        for j in range(gens):
            w=2**j
            c=bound(L/w,U/w)
            assert c>0
            total+=c/w
        best=min(best,families*L*L*total)
    return best

# Constants for e^-1 are refined using a rational even/odd Taylor pair,
# independently of the 10^-7 grid used for the interval coefficients.
odd=sum((Q((-1)**k, __import__('math').factorial(k)) for k in range(40)),Q(0))
even=odd+Q(1,__import__('math').factorial(40))
y0=Q(36787944117,10**11);y1=Q(36787944118,10**11)
assert y0<odd<even<y1
py=Q(93,400)
assert y0*(1-y1)>py
A=Q(859,500)
assert 1/y1-1>A

def J(x):
    return (3+x)/(2*(1-2*x)**2)

def R(s):
    x=Q(1,s)
    return y1*(1-y1)*x/(1-x)+y1*y1*x*x*(J(x)+1/(4*(1-x)**2))

def F(s):
    return Q(s**s-2*(s-1)**s+(s-2)**s+s*(s-2)**(s-2),s**s)

def convex(s,h,H):
    x=Q(1,s); B=1/(2*(1-h)**2);D0=J(x)+B
    return D0/H+B*(2*x+H*x*x)+A*H*x*x/2

def local_s(s,M,Hmax):
    h=Q(M,s);x=Q(1,s)
    assert max(convex(s,h,Q(4)),convex(s,h,Hmax))<A

def choose2(n): return n*(n-1)//2

outside={}
limits={}
for s,M in [(18,9),(19,10),(20,10),(21,11),(22,11)]:
    up=F(s)-(1-y1)**2
    limits[s]=up
    assert up<py*(1-a0)**2/2
    assert F(s)<Q(1,2) and up<(py-Q(1,9))/4
    # Exact exterior integer lower bound on ab.
    lim=2*up*s*s/py
    amin=min((s-d)*(s-e) for d in range(s+1) for e in range(s+1) if d*d+e*e<lim)
    assert Q(amin,s*s)>Q(M-1,s)
    assert (1-a0)*s<M
    out=2*(s//M*choose2(M)+choose2(s%M))
    local_s(s,M,Q(out))
    outside[s]=amin

h=Q(517,1000)
up=R(23)
assert up<py*(1-a0)**2/2 and up<(py-Q(1,9))/4
assert (1-y0)**2+up<Q(1,2)
assert py*(1-h)**2/4>up
for s in range(23,28):
    M=int(s*h)
    local_s(s,M,Q(M*s))
assert max(convex(28,h,Q(4)),convex(28,h,h*28**2))<A

x=Q(1,18)
# H<=3: total exterior <=4; interior sum per block <=4.
assert 1-7*x>Q(3,5)
assert exp_l(2-2/(1-4*x))>D*Q(11,20)
assert J(x)+(1+3*x)**2/(2*(1-3*x)**4)<4
assert Q(3,5)*Q(11,20)*18>4
# A traditionally frozen block has mass > .54 and contributes both centres.
freeze=Q(27,50)
assert exp_u(-1)+exp_u(freeze-1)<D
assert py*freeze*freeze/4>max(*limits.values(),up)
assert bound(Q(0),delta)>0
split_gain=tree(delta/2,2)
results=[]
for s,M in [(18,9),(19,10),(20,10),(21,11),(22,11),(23,None)]:
    h0=h if M is None else Q(M+1,s)
    one=tree(h0,1)
    needed=up if M is None else limits[s]
    assert min(split_gain,one)>needed,(s,split_gain,one,needed)
    # Rounded down only for display.
    results.append(dict(s=s,masa_de_pornire=str(h0),prag_delta=str(delta),
      castig_copii_min=int(split_gain*10**8),castig_bloc_min=int(one*10**8),
      cat_este_necesar_max=ceil(needed.numerator*10**8,needed.denominator),
      minim_prod_interior=outside.get(s)))
print(json.dumps(dict(passed=True,scale=10**8,domains=results),indent=2))
