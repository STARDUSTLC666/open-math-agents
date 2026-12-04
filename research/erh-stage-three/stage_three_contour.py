"""Verified cubic Dedekind-zeta jets via a Gaussian Cauchy integral. See stage-three.md."""
import argparse
import json
from math import isqrt

from stage_three_fields import HERE, PATH as MODELS, at, disc, require, verify as verify_models
from stage_three_sections import PATH as SECTIONS, C, H, inverse, schur

OUT = HERE / 'stage-three-contour.json'
N, STEP, K, Q, B = 8192, 5, 720, 208, 36


def maximal(p):
    d=abs(disc(p))
    for l in range(2,isqrt(d)+1):
        if d%(l*l) or any(l%j==0 for j in range(2,isqrt(l)+1)):
            continue
        for a in range(l):
            if at(p,a)%l==0 and (3*a*a+2*p[2]*a+p[1])%l==0:
                require(at(p,a)%(l*l)!=0, 'nonmaximal power order')


def ideal_rows(fields):
    from flint import nmod_poly,fmpz_mat
    sp=list(range(N+1))
    for l in range(2,isqrt(N)+1):
        if sp[l]==l:
            for j in range(l*l,N+1,l):
                if sp[j]==j: sp[j]=l
    primes=[l for l in range(2,N+1) if sp[l]==l]
    rows=[]
    for f in fields:
        p=f['rep']; maximal(p); counts={}
        for l in primes:
            degs=[g.degree() for g,_ in nmod_poly(p,l).factor()[1]]
            e,t=0,l
            while t<=N: e+=1;t*=l
            v=[1]+[0]*e
            for d in degs:
                for j in range(d,e+1): v[j]+=v[j-d]
            counts[l]=v
        vals=[0,1]
        for n in range(2,N+1):
            l=sp[n];t=n;e=0
            while t%l==0: t//=l;e+=1
            vals.append(vals[t]*counts[l][e])
        rows.append(vals[1:])
    return fmpz_mat(rows),[sum(row) for row in rows]


def arch(x,D,real):
    from flint import arb
    pi=arb.pi(); g=(x/2).gamma(); extra=g if real else ((x+1)/2).gamma()/pi.sqrt()
    return ((x/2)*(arb(D).log()-3*pi.log())).exp()*g*g*extra


def cauchy_error(D,real):
    from flint import arb
    pi=arb.pi()
    def M(x,den):
        x=arb(x); b=1/arb(den)
        gauss=(((x+2)**2+1)/32).exp()
        return 8*arch(x,D,real)*gauss*(pi/b).sqrt()*(2*x*x+1/b)/(x-3)
    # 1/(2*pi) is harmlessly bounded by one. The factor two includes both centers.
    quad=2*(M(4,64)+M(16,64))/((2*pi*6*STEP).exp()-1)
    tail=2*M(10,128)*(-arb(K)**2/(STEP**2*128)).exp()
    series=2*M(44,64)*arb(N)**(-42)
    return quad+tail+series


def samples(fields):
    from flint import acb,arb,fmpz_mat
    coeff,sums=ideal_rows(fields); den=1<<Q
    # The entire finite Dirichlet evaluation reduces to a small-integer matrix
    # product after each n^{-10-it} is rounded with an explicitly checked radius.
    phases=[];weights=[]
    for n in range(1,N+1):
        phases.append(acb(0,-arb(n).log()/STEP).exp());weights.append(arb(den)/n**10)
    out=[[] for _ in fields]
    for k0 in range(0,K+1,20):
        width=min(20,K+1-k0); rows=[]
        for phase,weight in zip(phases,weights):
            z=weight*(phase**k0); row=[]
            for _ in range(width):
                for v in (z.real,z.imag):
                    w=v.mid().floor().unique_fmpz()
                    require(w is not None and abs(v-w)<=1, 'sample rounding bound')
                    row.append(w)
                z*=phase
            rows.append(row)
        block=coeff*fmpz_mat(rows)
        for i,total in enumerate(sums):
            for j in range(width):
                out[i].append(acb(arb(block[i,2*j],total)/den,arb(block[i,2*j+1],total)/den))
    return out


def weights(v,center,sgn):
    from flint import acb
    u=v-center; a=(u*u/32).exp();prev=acb(0);w=acb(0);out=[]
    for j in range(27):
        w=(a-sgn*w)/u;out.append(w)
        nxt=(sgn*u*a+prev)/(16*(j+1));prev,a=a,nxt
    return out


def bounded_floors(f, values, kernels, old):
    from flint import acb,arb,arb_series,ctx
    ctx.cap=27
    d=disc(f['rep']);D=abs(d);real=d>0; err=cauchy_error(D,real)
    require(err<arb(2)**(-120),'analytic tail budget')
    acc=[arb(0) for _ in range(27)]; pi=arb.pi()
    for k,(z,(v,g,extra,kern)) in enumerate(zip(values,kernels,strict=True)):
        A=((v/2)*(arb(D).log()-3*pi.log())).exp()*g*g*(g if real else extra)
        w=v*(v-1)*A*z*(1 if k==0 else 2)
        for j in range(27): acc[j]+=(w*kern[j]).real
    xi=arb_series([u/(2*STEP*pi)+arb(0,err) for u in acc]);t=arb_series([2,1]); u=arb_series([0,arb(3)/4])
    g=(t/2).rgamma();other=g if real else ((t+1)/2).rgamma()*pi.sqrt()
    regular=xi*((t/2)*(3*pi.log()-arb(D).log())).exp()*g*g*other/t
    scaled=(1-u)**8*regular(3*u/(1-u));bounds=[]
    for i,h in enumerate(old):
        ball=scaled[i]; center=arb(2*h+1)/(2*C);delta=abs(ball-center).abs_upper()
        require(delta<arb(2)**(-B),f'coefficient disagreement or wide enclosure at {f["rep"]}, j={i}: {ball}, delta={delta}')
        bounds.append(int((delta*C).ceil().unique_fmpz()))
    return bounds


def verify(data,models,sections):
    require(data['N']==N and data['step_den']==STEP and data['K']==K and data['center_precision_bits']==96 and data['uniform_radius_bits']==B,'bad contour metadata')
    cubic=[(f,r) for f,r in zip(models['fields'],sections['rows'],strict=True) if f['degree']==3]
    W=1<<(96-B); out=[]
    for log,(f,r) in zip(data['fields'],cubic,strict=True):
        require(log['rep']==f['rep'] and r['rep']==f['rep'] and len(log['coefficient_errors_ulp'])==27, 'unexpected contour row')
        require(all(type(e) is int and 0<=e<=W for e in log['coefficient_errors_ulp']),'out-of-budget contour error')
        # Replay the inverse with the outward, wider radius certified by the contour.
        m=r['n4_inverse']['degree']; e,den=inverse(r['floors'],m)
        a=[2*h+1 for h in r['floors']];q=[]
        for j in range(m+1):
            v=(den if j==0 else 0)-sum(a[i]*q[j-i] for i in range(1,min(26,j)+1))
            q.append((2*v+a[0])//(2*a[0]))
        wide=e+(2*W-1)*27*sum(map(abs,q))
        require(8*wide<den,'wide inverse did not certify the closed disk');out.append((wide,den))
        widths=log['coefficient_errors_ulp']
        require(schur(r['floors'][:18],widths[:18])==r['n3_inside'],'enclosed n=3 root count mismatch')
    return out


def rebuild(models,sections):
    from flint import acb,arb,ctx
    ctx.prec=320;ctx.cap=27
    fs=[f for f in models['fields'] if f['degree']==3];old={tuple(r['rep']):r['floors'] for r in sections['rows']}
    kernels=[]; pi=arb.pi()
    for k in range(K+1):
        v=acb(10,arb(k)/STEP); a=weights(v,2,-1);b=weights(v,-1,1)
        kernels.append((v,(v/2).gamma(),((v+1)/2).gamma()/pi.sqrt(),[x+y for x,y in zip(a,b)]))
    zs=samples(fs); logs=[]
    for i,(f,z) in enumerate(zip(fs,zs)):
        bounds=bounded_floors(f,z,kernels,old[tuple(f['rep'])]);logs.append(dict(rep=f['rep'],coefficient_errors_ulp=bounds))
    return dict(N=N,step_den=STEP,K=K,uniform_radius_bits=B,center_precision_bits=96,fields=logs)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--rebuild',action='store_true');ns=ap.parse_args()
    models=json.loads(MODELS.read_text(encoding='utf-8'));verify_models(models);sections=json.loads(SECTIONS.read_text(encoding='utf-8'))
    data=rebuild(models,sections) if ns.rebuild else json.loads(OUT.read_text(encoding='utf-8'))
    if ns.rebuild: (HERE/'stage-three-contour-candidate.json').write_text(json.dumps(data,indent=1)+'\n',encoding='utf-8')
    rows=verify(data,models,sections)
    if ns.rebuild: OUT.write_text(json.dumps(data,indent=1)+'\n',encoding='utf-8')
    print(f'PASS: 27 analytic intervals x {len(rows)} cubics, 18- and 27-term root counts, every wide inverse < 1/8.')
