import itertools, sys, random
def run(p,a,full4):
    sq={(x*x)%p for x in range(p)}
    assert (-a)%p not in sq and (p-1) in sq
    inv=lambda x: pow(x,p-2,p)
    def pmul(f,g):
        r=[0]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            if x:
                for j,y in enumerate(g): r[i+j]=(r[i+j]+x*y)%p
        return r
    def trim(f):
        while len(f)>1 and f[-1]==0: f=f[:-1]
        return f
    mobs=[]
    seen=set()
    for al,be,ga,de in itertools.product(range(p),repeat=4):
        if (al*de-be*ga)%p==0: continue
        # normalize projective
        for x in (ga,de,al,be):
            if x: s=inv(x); break
        key=tuple((s*t)%p for t in (al,be,ga,de))
        if key in seen: continue
        seen.add(key); mobs.append(key)
    def F(m):
        al,be,ga,de=m
        P=[be,al]; Q=[de,ga]
        H=[(x+a*y)%p for x,y in itertools.zip_longest(pmul(P,P),pmul(Q,Q),fillvalue=0)]
        return trim(pmul(pmul(P,Q),H))
    Fs={m:F(m) for m in mobs}
    def is_c_sq(f):
        f=trim(f); d=len(f)-1; lc=f[-1]
        if d%2: return None
        g=[x*inv(lc)%p for x in f]  # monic
        # sqrt monic
        k=d//2; s=[0]*(k+1); s[k]=1
        inv2=inv(2)
        for i in range(k-1,-1,-1):
            # coefficient of x^(k+i) in s^2 = g[k+i]
            acc=sum(s[j]*s[k+i-j] for j in range(i+1,k+1) if 0<=k+i-j<=k)
            s[i]=(g[k+i]-acc)*inv2%p
        if trim(pmul(s,s))!=trim(g): return None
        return lc
    bad=0;cnt=0
    ident=(1,0,0,1)
    # Hstab group: maps R with H∘R ∝ H for M=id: R in mobs with F-H-part proportional
    def Hpoly(m):
        al,be,ga,de=m
        return trim([(x+a*y)%p for x,y in itertools.zip_longest(pmul([be,al],[be,al]),pmul([de,ga],[de,ga]),fillvalue=0)])
    H0=Hpoly(ident)
    def compose(m1,m2): # m1∘m2
        a1,b1,c1,d1=m1; a2,b2,c2,d2=m2
        return ((a1*a2+b1*c2)%p,(a1*b2+b1*d2)%p,(c1*a2+d1*c2)%p,(c1*b2+d1*d2)%p)
    def norm(m):
        for x in (m[2],m[3],m[0],m[1]):
            if x: s=inv(x); break
        return tuple((s*t)%p for t in m)
    stab=[R for R in mobs if (lambda h:len(h)==3 and all((h[i]*H0[2]-H0[i]*h[2])%p==0 for i in range(3)))(Hpoly(R))]
    print('p',p,'a',a,'|PGL2|',len(mobs),'|stab|',len(stab))
    tuples=[]
    for m in (2,3):
        for rest in itertools.product(mobs,repeat=m-1):
            tuples.append((ident,)+rest)
    if full4:
        for rest in itertools.product(mobs,repeat=3): tuples.append((ident,)+rest)
    else:
        for R in stab:
            M2=norm(R)
            for M3 in mobs:
                for R2 in stab: tuples.append((ident,M2,M3,norm(compose(R2,M3))))
    for t in tuples:
        f=[1]
        for m in t: f=pmul(f,Fs[m])
        r=is_c_sq(f); cnt+=1
        if r is not None and r not in sq:
            bad+=1
            if bad<3: print('COUNTEREXAMPLE',t,r)
    print('checked',cnt,'bad',bad)
run(5,2,len(sys.argv)>1)
run(13,2,False)
