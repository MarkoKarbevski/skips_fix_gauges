"""Residual networks under pre-RMSNorm with epsilon = 0: the rank of the Jacobian in the parameters.

Numeric check of Theorem 1 of the note of 23 December 2026 on residual networks for epsilon = 0
(lean/SkipsLean/ResidualZero/Theorem.lean): for random weights and inputs the rank is
P - (d(d-1)/2 + 1) minus the symmetries inside the blocks. A network agrees when the singular value
number r, the claimed rank, is at least 1000 times the next one.
"""
import numpy as np, itertools, math, time
import torch
torch.set_default_dtype(torch.float64)
def rot0(dh,ang):
    R=torch.zeros(dh,dh)
    for j,a in enumerate(ang):
        c,s=math.cos(a),math.sin(a); R[2*j,2*j]=c;R[2*j,2*j+1]=s;R[2*j+1,2*j]=-s;R[2*j+1,2*j+1]=c
    return R
ACT={'tanh':torch.tanh,'gelu':lambda z:0.5*z*(1+torch.erf(z/math.sqrt(2))),'silu':lambda z:z*torch.sigmoid(z)}
def make(d,T,din,dout,blocks,H,dh,skip,ang=None,bias=None,mask='causal',q=None):
    q=q or d+1; sh=[('E',(din,d))]
    for l,b in enumerate(blocks):
        if b=='att': sh+=[(f'{l}Q',(H,d,dh)),(f'{l}K',(H,d,dh)),(f'{l}V',(H,d,dh)),(f'{l}O',(H,dh,d))]
        elif b in('tanh','gelu'): sh+=[(f'{l}c',(d,q)),(f'{l}a',(q,d))]
        else: sh+=[(f'{l}c',(d,q)),(f'{l}e',(d,q)),(f'{l}a',(q,d))]
    sh+=[('D',(d,dout))]
    M=torch.tril(torch.ones(T,T)) if mask=='causal' else torch.ones(T,T)
    if mask=='last': M=torch.eye(T); M[-1]=1
    if mask=='last_only':  # only the last token sees itself and the others; the others see the first token
        M=torch.zeros(T,T); M[:,0]=1; M[-1]=1
    KK=torch.stack([torch.stack([torch.linalg.matrix_power(rot0(dh,ang),t-s) if t>=s else torch.linalg.matrix_power(rot0(dh,ang).T,s-t) for s in range(T)]) for t in range(T)]) if ang else None
    N=lambda h: math.sqrt(d)*h/h.norm(dim=-1,keepdim=True)
    def f(p,x):
        W={};i=0
        for n,s in sh:
            k=int(np.prod(s)); W[n]=p[i:i+k].reshape(s); i+=k
        h=x@W['E']
        for l,b in enumerate(blocks):
            n=N(h)
            if b=='att':
                Q=torch.einsum('ta,iab->itb',n,W[f'{l}Q']);K=torch.einsum('ta,iab->itb',n,W[f'{l}K']);V=torch.einsum('ta,iab->itb',n,W[f'{l}V'])
                S=torch.einsum('itb,isb->its',Q,K) if KK is None else torch.einsum('itb,tsbc,isc->its',Q,KK,K)
                S=S/math.sqrt(dh)
                if bias is not None: S=S+bias
                S=S.masked_fill(M==0,-1e9); o=torch.einsum('its,isb,iba->ta',torch.softmax(S,-1),V,W[f'{l}O'])
            elif b in('tanh','gelu'): o=ACT[b](n@W[f'{l}c'])@W[f'{l}a']
            else: o=(ACT['silu' if b=='swiglu' else 'gelu'](n@W[f'{l}c'])*(n@W[f'{l}e']))@W[f'{l}a']
            h=(h if skip else 0)+o
        return N(h)@W['D']
    P=sum(int(np.prod(s)) for _,s in sh); return f,P,q
def rank(d,T,blocks,H,dh,skip,ang=None,usebias=False,mask='causal',seed=0):
    torch.manual_seed(seed); din=dout=d+1
    bias=torch.randn(H,T,T) if usebias else None
    f,P,q=make(d,T,din,dout,blocks,H,dh,skip,ang,bias,mask)
    p=torch.randn(P); n=int(3*P/(T*(dout-1)))+4
    X=torch.randn(n,T,din)
    J=torch.func.vmap(torch.func.jacrev(f),in_dims=(None,0))(p,X).reshape(-1,P)
    s=torch.linalg.svdvals(J/J.norm(dim=0,keepdim=True).clamp_min(1e-300)).numpy(); s=s/s[0]
    head=(dh if ang else dh*dh)+dh*dh; g=d*(d-1)//2+1
    sym=sum(H*head if b=='att' else (q if b in('swiglu','geglu') else 0) for b in blocks)
    r=P-(1 if skip else len(blocks)+1)*g-sym
    return P,r,s[r-1],(s[r] if r<len(s) else 0)
t0=time.time(); tot=bad=0; worst=np.inf; badl=[]
lists=[('att',),('att','att'),('att','tanh'),('gelu','att'),('att','swiglu'),('geglu','att'),('att','swiglu','att'),('tanh','att','tanh'),('tanh',),('tanh','tanh'),('swiglu',),('swiglu','swiglu'),('geglu','geglu')]
for (d,H,dh,ang) in ((2,1,2,None),(2,2,1,None),(3,3,1,None),(4,2,2,None),(2,1,2,(1.,)),(4,2,2,(1.,)),(4,1,4,(1.,.37))):
    for bl in lists:
        for mask,T in (('causal',3),('last_only',3)):
            if 'att' not in bl and mask!='causal': continue
            P,r,a,b=rank(d,T,bl,H,dh,True,ang,usebias=(tot%2==0),mask=mask,seed=tot); tot+=1; worst=min(worst,a/max(b,1e-17))
            if not a>1e3*max(b,1e-17): bad+=1; badl.append((d,H,dh,ang,bl,mask,P,r,'%.1e %.1e'%(a,b)))
print(tot,'residual networks at epsilon=0;',tot-bad,'at the predicted rank; smallest ratio %.1e; %.0f s'%(worst,time.time()-t0))
for b in badl: print(b)
