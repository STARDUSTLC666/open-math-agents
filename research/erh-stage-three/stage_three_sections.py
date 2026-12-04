"""B=3 section tests: Arb enclosures on abelian rows, numerical inputs on other cubics."""
import argparse
import json
import subprocess
from fractions import Fraction
from math import gcd
from pathlib import Path

from stage_three_fields import HERE, PATH as MODELS, require, verify as verify_models

PATH = HERE / 'stage-three-sections.json'
BITS = 96
C = 1 << BITS
H = 1 << 80
TERMS = {n:(n+1)**2+2 for n in (3, 4)}
CYCLIC = {(-1, -2, 1, 1):7, (-1, -3, 0, 1):9}


def kind(f):
    p = tuple(f['rep']); s = f['disc_squareclass']
    if len(p) == 2:
        return 'rational', 1
    if len(p) == 3:
        return 'quadratic', s if s % 4 == 1 else 4*s
    if p in CYCLIC:
        return 'cyclic cubic', CYCLIC[p]
    return 'other cubic', None


def arb_boxes(f):
    from flint import acb, acb_series, arb, ctx, dirichlet_char, fmpz
    ctx.prec, ctx.cap = 384, TERMS[4]
    which, D = kind(f); q = abs(D); rank = f['degree']
    x = acb_series([0, 1]); r = arb(3)/4; u = x*r; t = (2+u)/(1-u); s = 2+x
    direct = (t-1)*t.zeta()
    reg = 1+(s-1)*s.zeta(deflate=True)
    if which != 'rational':
        candidates = [dirichlet_char(q,j) for j in range(1,q) if gcd(j,q) == 1]
        if which == 'quadratic':
            def chi(n):
                e = 0
                while n%2 == 0:
                    n //= 2; e += 1
                two = 0 if D%2 == 0 else (1 if D%8 in (1,7) else -1)
                return two**e*int(fmpz(D).jacobi(n))
            chars = [c for c in candidates if c.is_primitive() and c.is_real() and all(c(k)==chi(k) for k in range(1,q+1))]
            require(len(chars)==1, 'quadratic character')
        else:
            chars = [c for c in candidates if c.is_primitive() and c.order()==3 and c(-1)==1]
            require(which=='cyclic cubic' and len(chars)==2, 'even cubic characters')
        hurwitz = {k:s.zeta(acb(k)/q) for k in range(1,q+1) if gcd(k,q)==1}
        qpow = (-s*arb(q).log()).exp()
        for c in chars:
            direct *= t.dirichlet_l(c)
            reg *= qpow * sum(c(k)*z for k,z in hurwitz.items())
    a = (1-u)**(rank+5)*direct
    b = (1-u)**(rank+5)*reg(3*u/(1-u))
    result = []
    for j in range(TERMS[4]):
        h = (C*a[j].real).floor().unique_fmpz()
        require(h is not None and a[j].overlaps(b[j]), f'Arb series disagree: {j}')
        h = int(h)
        for ball in (a[j], b[j]):
            require(ball.imag.contains(0) and arb(h)/C < ball.real and ball.real < arb(h+1)/C, 'Arb enclosure')
        result.append(h)
    return result


def gp_rows(exe, fields, prec, alternative):
    vec = ','.join('Polrev(['+','.join(map(str,f['rep']))+'],y)' for f in fields)
    comp = ('z=2+t+O(t^30);h=(z-1)*lfun(K,z);g=(1-u)^(d+5)*subst(h,t,3*u/(1-u))' if alternative else
            's=(2+u)/(1-u);g=(1-u)^(d+5)*(s-1)*lfun(K,s)')
    code = '\n'.join([f'default(realprecision,{prec});',f'V=[{vec}];', 'u=3/4*(x+O(x^30));',
        'for(i=1,#V,d=poldegree(V[i]);K=nfinit(V[i]);'+comp+';print(vector(27,j,floor(2^96*polcoef(g,j-1))));P=sum(j=0,26,polcoef(g,j)*x^j);P3=sum(j=0,17,polcoef(g,j)*x^j);rr=abs(polroots(P3));print(sum(j=1,#rr,rr[j]<1));print(vecmin(abs(polroots(P)))*3/4))', 'quit', ''])
    run = subprocess.run([exe,'-fq'], input=code, text=True, capture_output=True, timeout=150, check=True)
    require(not run.stderr.strip(), 'PARI errors: '+run.stderr[:500]); lines=run.stdout.strip().splitlines()
    require(len(lines)==3*len(fields), 'PARI row count')
    return [(json.loads(lines[j]),int(lines[j+1]),lines[j+2].strip()) for j in range(0,len(lines),3)]


def imul(a,b):
    products=[x*y for x in a for y in b]
    return min(products)//C, -(-max(products)//C)


def idiv(a,b):
    require(b[1]<0 or b[0]>0, 'interval division across zero')
    q=[Fraction(x*C,y) for x in a for y in b]
    return int(min(q)//1), int(-(-max(q)//1))


def minabs(a):
    return min(map(abs,a)) if a[0]>0 or a[1]<0 else 0


def schur(boxes, radius=0):
    # For the larger constant endpoint c, P - (lead/c)*reverse(P)
    # loses its top term and has the same inside count by Rouche. A boundary
    # zero would persist in the reduced polynomial. Reversal exchanges inside
    # and outside, counting missing top degrees as reciprocal zeros at zero.
    def count(a):
        m=len(a)-1
        if not m:
            require(minabs(a[0])>0,'undecided final constant'); return 0
        swapped = minabs(a[-1]) > max(map(abs,a[0]))
        if swapped:
            a=a[::-1]
        require(minabs(a[0]) > max(map(abs,a[-1])), f'undecided Schur step {m}')
        q=idiv(a[-1],a[0]); b=[]
        for i in range(m):
            lo,hi=imul(q,a[m-i]); b.append((a[i][0]-hi,a[i][1]-lo))
        n=count(b)
        return m-n if swapped else n
    radii=[radius]*len(boxes) if type(radius) is int else radius
    return count([(h-w,h+1+w) for h,w in zip(boxes,radii,strict=True)])


def inverse(boxes, m):
    a=[2*h+1 for h in boxes]; k=len(a)-1; den=2*C*H; q=[]
    require(a[0]>0, 'constant')
    for j in range(m+1):
        v=(den if j==0 else 0)-sum(a[i]*q[j-i] for i in range(1,min(k,j)+1))
        q.append((2*v+a[0])//(2*a[0]))
    err=[den]+[0]*(m+k)
    for i,ai in enumerate(a):
        for j,qj in enumerate(q):
            err[i+j]-=ai*qj
    return sum(map(abs,err))+len(a)*sum(map(abs,q)),den


def find_inverse(boxes):
    for n in (64,128,256,384,512,768,1024,1536):
        e,d=inverse(boxes,n)
        if 8*e<d:
            return dict(degree=n,error=e,den=d)
    raise ValueError('inverse error too large')


def signs(boxes):
    # Evaluate P at rational endpoints in w; the tabulated polynomial uses X=w/(3/4).
    endpoints=(Fraction(740830,10**6),Fraction(740831,10**6))
    intervals=[tuple(sum(Fraction(h+j,C)*(w*4/3)**i for i,h in enumerate(boxes)) for j in (0,1)) for w in endpoints]
    require(intervals[0][0]>0 and intervals[1][1]<0, 'no strict sign change')
    return [[str(v) for v in pair] for pair in intervals]


def build(fields, exe):
    import flint
    require(flint.__version__=='0.9.0','unexpected python-flint')
    gpver=subprocess.check_output([exe,'--version-short'], text=True).strip()
    require(gpver=='2.19.1','expected PARI 2.19.1')
    g0=gp_rows(exe,fields,80,False);g1=gp_rows(exe,fields,125,True); rows=[]
    for f,(bs,c,r),(bs2,c2,r2) in zip(fields,g0,g1,strict=True):
        require(bs==bs2 and c==c2 and abs(Fraction(r)-Fraction(r2))<Fraction(1,10**50),'PARI paths disagree')
        tag,D=kind(f)
        if D is not None:
            require(arb_boxes(f)==bs, 'PARI and Arb differ')
        row=dict(rep=f['rep'],kind=tag,inputs='Arb' if D is not None else 'PARI numerical',
                 floors=bs,n3_inside=c,n4_min_root_approx=r,n4_inverse=find_inverse(bs))
        if tuple(f['rep'])==(-1,-2,1,1):
            row['n3_bracket']=signs(bs[:TERMS[3]])
        rows.append(row)
    return dict(B=3,terms={'3':18,'4':27},radius='3/4',bits=BITS,pari=gpver,
                python_flint=flint.__version__,flint=flint.__FLINT_VERSION__,rows=rows)


def verify(fields,data):
    require(data['B']==3 and data['bits']==BITS and data['radius']=='3/4' and data['terms']=={'3':18,'4':27},'metadata')
    fails=rigorous=0
    for f,row in zip(fields,data['rows'],strict=True):
        tag,D=kind(f);bs=row['floors'];require(len(bs)==TERMS[4] and all(type(h) is int for h in bs),'inputs')
        require(row['rep']==f['rep'] and tag==row['kind'] and row['inputs']==('Arb' if D is not None else 'PARI numerical'),'row ID')
        a=schur(bs[:TERMS[3]]); b=schur(bs)
        require(a==row['n3_inside'] and b==0, 'root count'); fails+=int(a>0);rigorous+=int(D is not None)
        cert=row['n4_inverse']; m=cert['degree']; require(type(m) is int and 0<=m<=1536,'degree')
        e,d=inverse(bs,m);require((e,d)==(cert['error'],cert['den']) and 8*e<d,'inverse check')
        if tuple(f['rep'])==(-1,-2,1,1):
            require(signs(bs[:TERMS[3]])==row['n3_bracket'],'bracket')
    return fails,rigorous


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--rebuild', action='store_true');ap.add_argument('--gp')
    ns=ap.parse_args();models=json.loads(MODELS.read_text(encoding='utf-8'));verify_models(models);fields=models['fields']
    data=build(fields,ns.gp) if ns.rebuild else json.loads(PATH.read_text(encoding='utf-8'))
    fails,rigorous=verify(fields,data)
    if ns.rebuild:
        PATH.write_text(json.dumps(data,indent=1)+'\n', encoding='utf-8')
    print(f'PASS: n=3 has {fails} failing rows (one rigorous real bracket); n=4 all {len(fields)} integer tests pass.')
    print(f'Analytic inputs: {rigorous} Arb-enclosed, {len(fields)-rigorous} PARI numerical. No unconditional Lean stage 3.')
