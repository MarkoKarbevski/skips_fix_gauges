# Numeric checks for the note "GELU networks: the two cases left open" (21 December 2026),
# in the order they were run; their output is gelu_two_cases_check_2026-12-21.out.
# Theorem A (skipless GELU, no normalization) and Theorem B (residual GELU, eps = 0).

import torch, numpy as np, math
torch.set_default_dtype(torch.float64)
from torch.autograd.functional import jacobian

def gelu(z): return 0.5*z*(1+torch.erf(z/math.sqrt(2)))
def N0(h): return math.sqrt(h.shape[-1])*h/torch.linalg.norm(h,dim=-1,keepdim=True)

def shapes(d, din, dout, qs):
    s=[(din,d)]
    for q in qs: s += [(d,q),(q,d)]
    s.append((d,dout)); return s

def unflat(p, shp):
    out=[]; i=0
    for (a,b) in shp:
        out.append(p[i:i+a*b].reshape(a,b)); i+=a*b
    return out

def net(p, X, shp, kind):
    M=unflat(p,shp); E=M[0]; D=M[-1]; blocks=M[1:-1]
    h=X@E
    for l in range(0,len(blocks),2):
        W,V=blocks[l],blocks[l+1]
        if kind=="skipless_none": h=gelu(h@W)@V
        elif kind=="residual_eps0": h=h+gelu(N0(h)@W)@V
        elif kind=="skipless_eps0": h=gelu(N0(h)@W)@V
    if kind=="skipless_none": return (h@D).reshape(-1)
    return (N0(h)@D).reshape(-1)

def rank_report(p, shp, kind, predicted, din, dout, seed=0, Nmult=4):
    P=p.numel(); N=int(Nmult*P/dout)+5
    g=torch.Generator().manual_seed(seed)
    X=torch.randn(N,din,generator=g)
    J=jacobian(lambda q: net(q,X,shp,kind), p)
    s=torch.linalg.svdvals(J)
    s=s/s[0]
    r=predicted
    return P, (s[r-1].item(), s[r].item() if r<len(s) else 0.0)

def theta_dagger(d, din, dout, qs, lam=3.0, mus=None):
    mats=[torch.cat([torch.eye(d),torch.zeros(din-d,d)],0)]
    for q in qs:
        k=q-d
        mu = [ (0.55+0.4*(j+1)/(k+1))/d for j in range(k)] if mus is None else mus[:k]
        W=torch.cat([torch.eye(d)]+[-m*torch.ones(d,1) for m in mu],1)*lam
        V=torch.cat([torch.eye(d)]+[torch.ones(1,d) for _ in range(k)],0)
        mats += [W,V]
    mats.append(torch.cat([torch.eye(d),torch.zeros(d,dout-d)],1))
    return torch.cat([m.reshape(-1) for m in mats])

def theta_random(shp, seed):
    g=torch.Generator().manual_seed(1000+seed)
    return torch.cat([ (torch.randn(a,b,generator=g)/math.sqrt(a)).reshape(-1) for (a,b) in shp])

print("(A) skipless GELU, no normalization: bound P-(L+1)d^2; sigma_r and sigma_{r+1} (relative)")
for d in (2,3):
    din=dout=d+2
    for L in (2,3):
        for extra in (0,1,2):
            qs=[d+extra]*L; shp=shapes(d,din,dout,qs)
            P=sum(a*b for a,b in shp); r=P-(L+1)*d*d
            pd=theta_dagger(d,din,dout,qs)
            _,sd=rank_report(pd,shp,"skipless_none",r,din,dout)
            pr=theta_random(shp,d*100+L*10+extra)
            _,sr=rank_report(pr,shp,"skipless_none",r,din,dout)
            print(f"d={d} L={L} q={d+extra}: P={P} bound={r} | theta_dagger s_r={sd[0]:.2e} s_r+1={sd[1]:.2e} | random s_r={sr[0]:.2e} s_r+1={sr[1]:.2e}")

# ---- next cell ----
print("(B) residual GELU, pre-RMSNorm eps=0: bound P - d(d-1)/2 - 1 ; skipless eps=0 for comparison: P-(L+1)(d(d-1)/2+1)")
for d in (2,3,4):
    din=dout=d+2
    co=d*(d-1)//2+1
    for L in (1,2,3):
        for q in sorted(set([1,d-1,d,d+1])):
            if q<1: continue
            qs=[q]*L; shp=shapes(d,din,dout,qs)
            P=sum(a*b for a,b in shp)
            pr=theta_random(shp,d*100+L*10+q)
            r=P-co
            _,s=rank_report(pr,shp,"residual_eps0",r,din,dout,seed=1)
            r2=P-(L+1)*co
            _,s2=rank_report(pr,shp,"skipless_eps0",r2,din,dout,seed=1)
            print(f"d={d} L={L} q={q}: P={P} | residual bound {r}: s_r={s[0]:.2e} s_r+1={s[1]:.2e} | skipless bound {r2}: s_r={s2[0]:.2e} s_r+1={s2[1]:.2e}")

# ---- next cell ----
def block_dir_matrix(W, V, ns):
    # rows: for each n on the sphere, the wedge (D_theta g(n) psi) ^ n, i<j; columns: psi = (psi_W, psi_V)
    d,q=W.shape
    p=torch.cat([W.reshape(-1),V.reshape(-1)])
    def phi(pp):
        Wp=pp[:d*q].reshape(d,q); Vp=pp[d*q:].reshape(q,d)
        G=gelu(ns@Wp)@Vp            # (N,d)
        return G
    Jg=jacobian(phi,p)              # (N,d,P)
    rows=[]; rows0=[]
    iu=[(i,j) for i in range(d) for j in range(i+1,d)]
    for k in range(ns.shape[0]):
        n=ns[k]; Jk=Jg[k]           # (d,P)
        for (i,j) in iu:
            rows.append(n[j]*Jk[i]-n[i]*Jk[j])
        rows0.append(Jk)
    A=torch.stack(rows); A0=torch.cat(rows0,0)
    return A, A0

def sphere_pts(d,N,seed):
    g=torch.Generator().manual_seed(seed)
    x=torch.randn(N,d,generator=g); return N0(x)

print("dim V' (D_theta g(n) psi parallel to n on the sphere) and dim V (= 0 on the sphere), wide GELU block")
for d in (2,3,4):
    for Q in (1,d,2*d,3*d+1):
        g=torch.Generator().manual_seed(7*d+Q)
        W=torch.randn(d,Q,generator=g)/math.sqrt(d); V=torch.randn(Q,d,generator=g)/math.sqrt(Q)
        ns=sphere_pts(d,4*2*d*Q+20,d+Q)
        A,A0=block_dir_matrix(W,V,ns)
        s=torch.linalg.svdvals(A); s=s/s[0]; s0=torch.linalg.svdvals(A0); s0=s0/s0[0]
        P=2*d*Q
        print(f"d={d} Q={Q}: params {P}; smallest singular values of wedge map: {s[P-2].item():.2e}, {s[P-1].item():.2e}; of plain map: {s0[P-1].item():.2e}")

# special block of the proof: read columns near +-e1
print("special block: columns c_j = s_j e1 + small perturbation")
for d in (2,3):
    for Q in (d,2*d+1):
        g=torch.Generator().manual_seed(99+d+Q)
        signs=torch.tensor([1.0 if j%2==0 else -1.0 for j in range(Q)])
        W=torch.zeros(d,Q); W[0,:]=signs; W=W+0.15*torch.randn(d,Q,generator=g)
        V=torch.randn(Q,d,generator=g)/math.sqrt(Q)
        ns=sphere_pts(d,4*2*d*Q+20,5+d+Q)
        A,A0=block_dir_matrix(W,V,ns)
        s=torch.linalg.svdvals(A); s=s/s[0]; P=2*d*Q
        print(f"d={d} Q={Q}: smallest singular values of wedge map {s[P-2].item():.2e}, {s[P-1].item():.2e}")

# ---- next cell ----
import mpmath as mp
mp.mp.dps=60
def mgelu(z): return z*(1+mp.erf(z/mp.sqrt(2)))/2
def mgelup(z): return (1+mp.erf(z/mp.sqrt(2)))/2 + z*mp.exp(-z*z/2)/mp.sqrt(2*mp.pi)

def wedge_matrix_mp(W, V, ns):
    d=len(W); Q=len(W[0])
    rows=[]
    pairs=[(i,k) for i in range(d) for k in range(i+1,d)]
    for n in ns:
        z=[mp.fsum(n[r]*W[r][j] for r in range(d)) for j in range(Q)]
        s=[mgelu(x) for x in z]; sp=[mgelup(x) for x in z]
        for (i,k) in pairs:
            row=[]
            for j in range(Q):
                # psi_c_j entries m (column j of psi_W)
                for m in range(d):
                    row.append(sp[j]*n[m]*(V[j][i]*n[k]-V[j][k]*n[i]))
            for j in range(Q):
                for m in range(d):
                    row.append(s[j]*((1 if m==i else 0)*n[k]-(1 if m==k else 0)*n[i]))
            rows.append(row)
    return mp.matrix(rows)

def test_mp(W, V, d, N, seed):
    rng=np.random.default_rng(seed)
    ns=[]
    for _ in range(N):
        x=rng.standard_normal(d); x=x/np.linalg.norm(x)*np.sqrt(d)
        ns.append([mp.mpf(float(v)) for v in x])
    Wm=[[mp.mpf(float(W[r,j])) for j in range(W.shape[1])] for r in range(d)]
    Vm=[[mp.mpf(float(V[j,r])) for r in range(d)] for j in range(V.shape[0])]
    A=wedge_matrix_mp(Wm,Vm,ns)
    s=mp.svd_r(A,compute_uv=False)
    s=sorted([abs(x) for x in s],reverse=True)
    return [mp.nstr(x/s[0],3) for x in s[-3:]]

d=2
for Q in (4,7):
    g=torch.Generator().manual_seed(7*d+Q)
    W=(torch.randn(d,Q,generator=g)/math.sqrt(d)).numpy(); V=(torch.randn(Q,d,generator=g)/math.sqrt(Q)).numpy()
    print("random block d=2 Q=",Q, "last three singular values (60 digits):", test_mp(W,V,d,2*2*d*Q+10,1))
Q=5
g=torch.Generator().manual_seed(99+d+Q)
signs=torch.tensor([1.0 if j%2==0 else -1.0 for j in range(Q)])
W=torch.zeros(d,Q); W[0,:]=signs; W=(W+0.15*torch.randn(d,Q,generator=g)); V=torch.randn(Q,d,generator=g)/math.sqrt(Q)
print("special block d=2 Q=5:", test_mp(W.numpy(),V.numpy(),d,2*2*d*Q+10,2))

# ---- next cell ----
print("Rank at the parameters of the construction with other lambda (the proof needs lambda > 2):")
for d in (2,3):
    din=dout=d+2
    for L in (2,3):
        for extra in (0,2):
            qs=[d+extra]*L; shp=shapes(d,din,dout,qs); P=sum(a*b for a,b in shp); r=P-(L+1)*d*d
            out=[]
            for lam in (1.0,1.5,3.0):
                pd=theta_dagger(d,din,dout,qs,lam=lam)
                _,sd=rank_report(pd,shp,"skipless_none",r,din,dout)
                out.append(f"lam={lam}: {sd[0]:.1e}/{sd[1]:.1e}")
            print(f"d={d} L={L} q={d+extra}: "+" | ".join(out))

# decay of the later network to its frozen (linear) form along a ray, at lambda=3, d=3, L=3, q=d+2
d=3; din=dout=d+2; L=3; qs=[d+2]*L; shp=shapes(d,din,dout,qs)
pd=theta_dagger(d,din,dout,qs,lam=3.0)
M=unflat(pd,shp); blocks=M[1:-1]; Dm=M[-1]
xi=torch.tensor([1.0,1.05,0.97])
mus=[(0.55+0.4*(j+1)/3)/d for j in range(2)]
print("mu*d =",[m*d for m in mus])
r_block=[(3*v)**2 for v in xi.tolist()]+[(3*m*xi.sum().item())**2 for m in mus]
print("rates r_j of block 1 along xi:",[round(v,3) for v in r_block], " max/2 =",max(r_block)/2)
lat=[(9*v)**2 for v in xi.tolist()]+[(9*m*xi.sum().item())**2 for m in mus]
print("smallest rate of block 2 along the frozen ray:",round(min(lat),3)," /2 =",min(lat)/2)
mp.mp.dps=80
def g_mp(n,W,V):
    d,q=W.shape
    z=[mp.fsum(n[r]*mp.mpf(float(W[r,j])) for r in range(d)) for j in range(q)]
    s=[mgelu(x) for x in z]
    return [mp.fsum(s[j]*mp.mpf(float(V[j,r])) for j in range(q)) for r in range(d)]
print(" t   -log||B_{>1}(t*lam*xi) - frozen|| / t^2   (should approach >= smallest later rate/2)")
for t in (2,3,4,5,6):
    h=[mp.mpf(t)*3*mp.mpf(float(v)) for v in xi]   # h_1 on the frozen ray
    x=h
    for l in (1,2):  # blocks 2 and 3 (index 1,2)
        x=g_mp(x,blocks[2*l],blocks[2*l+1])
    fro=[v*9 for v in h]
    diff=mp.sqrt(mp.fsum((x[i]-fro[i])**2 for i in range(d)))
    print(t, mp.nstr(-mp.log(diff)/t**2,5))

# ---- next cell ----
def scaled_small_writes_rank(d,L,q,tau,seed=3):
    din=dout=d+2; qs=[q]*L; shp=shapes(d,din,dout,qs); P=sum(a*b for a,b in shp)
    p=theta_random(shp,seed).clone()
    # writes times tau; S_tau: reads divided by tau (direction scaling)
    idx=0; S=torch.ones(P)
    for k,(a,b) in enumerate(shp):
        n=a*b
        if 1<=k<=2*L and k%2==0: p[idx:idx+n]*=tau          # writes V^l
        if 1<=k<=2*L and k%2==1: S[idx:idx+n]=1.0/tau        # reads W^l
        idx+=n
    N=int(4*P/dout)+5; X=torch.randn(N,din,generator=torch.Generator().manual_seed(11))
    J=jacobian(lambda qq: net(qq,X,shp,"residual_eps0"),p)
    s=torch.linalg.svdvals(J*S); s=s/s[0]
    r=P-(d*(d-1)//2+1)
    return P,r,s[r-1].item(),s[r].item()
for d,L,q in [(2,2,3),(3,2,2),(3,3,4)]:
    for tau in (1e-3,1e-5):
        P,r,a,b=scaled_small_writes_rank(d,L,q,tau)
        print(f"d={d} L={L} q={q} tau={tau}: P={P} predicted rank {r}: s_r={a:.2e} s_r+1={b:.2e}")

# ---- next cell ----
import mpmath as mp, numpy as np
mp.mp.dps=60
def mgelu(z): return z*(1+mp.erf(z/mp.sqrt(2)))/2
def mgelup(z): return (1+mp.erf(z/mp.sqrt(2)))/2 + z*mp.exp(-z*z/2)/mp.sqrt(2*mp.pi)
def wedge_matrix_mp(W, V, ns):
    d=len(W); Q=len(W[0]); rows=[]
    pairs=[(i,k) for i in range(d) for k in range(i+1,d)]
    for n in ns:
        z=[mp.fsum(n[r]*W[r][j] for r in range(d)) for j in range(Q)]
        s=[mgelu(x) for x in z]; sp=[mgelup(x) for x in z]
        for (i,k) in pairs:
            row=[]
            for j in range(Q):
                for m in range(d): row.append(sp[j]*n[m]*(V[j][i]*n[k]-V[j][k]*n[i]))
            for j in range(Q):
                for m in range(d): row.append(s[j]*((1 if m==i else 0)*n[k]-(1 if m==k else 0)*n[i]))
            rows.append(row)
    return mp.matrix(rows)
rng=np.random.default_rng(5)
for d,Q in [(2,3),(3,4),(3,6)]:
    a=[1+0.37*j for j in range(Q)]
    W=[[mp.mpf(a[j]) if r==0 else mp.mpf(0) for j in range(Q)] for r in range(d)]
    Vn=rng.standard_normal((Q,d)); V=[[mp.mpf(float(Vn[j,r])) for r in range(d)] for j in range(Q)]
    ns=[]
    for _ in range(2*2*d*Q+12):
        x=rng.standard_normal(d); x=x/np.linalg.norm(x)*np.sqrt(d); ns.append([mp.mpf(float(v)) for v in x])
    A=wedge_matrix_mp(W,V,ns)
    s=sorted([abs(v) for v in mp.svd_r(A,compute_uv=False)],reverse=True)
    print(f"d={d} Q={Q} columns a_j e_1: params {2*d*Q}, rows {A.rows}; last three singular values / largest:",[mp.nstr(v/s[0],3) for v in s[-3:]])

# ---- next cell ----
import numpy as np, itertools
# exists_rates_thetaDDaggerMlp: lam = 3, mu in (1/(2d), 1/d) distinct; check (a) and (b) at a Xi near all-ones, T = 2 tokens
def check(d, q, Lblocks, T=2, seed=0):
    rng=np.random.default_rng(seed); lam=3.0
    mus=[np.linspace(1/(2*d),1/d,q-d+2)[1:-1] for _ in range(Lblocks)]   # distinct, inside the open interval
    def read(l):
        return lam*np.hstack([np.eye(d)]+[-m*np.ones((d,1)) for m in mus[l]])
    def frozen(n): return lam*n
    Xi=1+0.01*rng.standard_normal((T,d))
    out=[]
    for k in range(Lblocks):
        r=[(Xi[t]@read(k)[:,j])**2 for t in range(T) for j in range(q)]
        inj = len(set(np.round(r,12)))==len(r)
        later=[]
        for tp in range(T):
            n=frozen(Xi[tp])            # g°_k(Xi_t')
            for l in range(k+1,Lblocks):
                later += [ (n@read(l)[:,j])**2 for j in range(q)]
                n=frozen(n)
        ok_b = (max(r) < min(later)) if later else True
        out.append((k, inj, ok_b, round(max(r),3), round(min(later),3) if later else None))
    return out
for d,q,L in [(2,2,3),(2,4,3),(3,5,4),(4,7,3)]:
    print(d,q,L, check(d,q,L))
