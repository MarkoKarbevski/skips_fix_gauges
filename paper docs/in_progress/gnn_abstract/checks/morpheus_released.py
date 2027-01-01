"""The fraud network that NVIDIA publishes with Morpheus: its released weights, without the parameters that never act or are stored twice.
Needs a folder with three files of https://github.com/nv-morpheus/Morpheus, folder examples/gnn_fraud_detection_pipeline: model/model.pt, training.csv and validation.csv.  The numbers of model.pt are read without running code from it.
  python3 morpheus_released.py FOLDER"""
import csv, pickletools, sys, zipfile
import numpy as np
from scipy import stats
D = sys.argv[1].rstrip('/')+'/'
z=zipfile.ZipFile(D+'model.pt'); names=z.namelist(); pk=[n for n in names if n.endswith('data.pkl')][0]
raw={n.rsplit('/',1)[1]:z.read(n) for n in names if '/data/' in n}
W={}; key=None; seen=None; ints=[]
for o,a,_ in pickletools.genops(z.read(pk)):      # the file is read as data and never unpickled
    n=o.name
    if n in('BINUNICODE','SHORT_BINUNICODE') and isinstance(a,str):
        if any(w in a for w in('weight','bias','embeds')): key=a; seen=None; ints=[]
        elif a in raw and key: seen=a; ints=[]
    elif n in('BININT','BININT1','BININT2') and key and seen is not None: ints.append(a)
    elif n=='REDUCE' and key and seen is not None and len(ints)>=4-1:
        num,off=ints[0],ints[1]; rest=ints[2:]; m=max(1,len(rest)//2); sh=tuple(rest[:m]); W[key]=np.frombuffer(raw[seen],'<f4',count=int(np.prod(sh)),offset=4*off).reshape(sh).astype(float); key=None
for k,v in W.items(): print(k,v.shape,'std %.4f  largest %.4f'%(v.std(),abs(v).max()))
print('parameters',sum(v.size for v in W.values()))
# ---- were the last-layer weights into clients and merchants ever trained?
b=np.sqrt(2)*np.sqrt(6/128); print('start distribution of DGL: uniform between -b and b, b = %.5f, std %.5f; biases uniform up to %.4f'%(b,b/np.sqrt(3),1/8))
for r in ('bought','issued','buy','sell'):
    for s in ('fc_neigh.weight','fc_self.weight'):
        v=W[f'layers.1.mods.{r}.{s}'].flatten(); print('  layer 2',r,s,'largest/b %.5f'%(abs(v).max()/b),'KS test against the start distribution p = %.3g'%stats.kstest(v/b,'uniform',args=(-1,2)).pvalue)
    v=W[f'layers.1.mods.{r}.fc_self.bias']; print('  layer 2',r,'bias largest %.4f'%abs(v).max(),'p = %.3g'%stats.kstest(v*8,'uniform',args=(-1,2)).pvalue)
# ---- the same output from the smaller network, on NVIDIA's own transactions
rows=[list(csv.reader(open(D+f))) for f in ('training.csv','validation.csv')]; h=rows[0][0]; assert h==rows[1][0]
M=np.array([[float(x) for x in r] for t in rows for r in t[1:]]); ic,im=h.index('client_node'),h.index('merchant_node'); drop={ic,im,h.index('index'),h.index('fraud_label')} if 'fraud_label' in h else {ic,im,0,len(h)-1}
X=M[:,[i for i in range(len(h)) if i not in drop]]; cl=np.unique(M[:,ic],return_inverse=True)[1]; me=np.unique(M[:,im],return_inverse=True)[1]
print('transactions',len(M),'features',X.shape[1],'clients',cl.max()+1,'merchants',me.max()+1,'| columns that never change',int((X.std(0)==0).sum()),'rank of the features',np.linalg.matrix_rank((X-X.mean(0))/(1e-4+X.std(0,ddof=1))))
X=(X-X.mean(0))/(1e-4+X.std(0,ddof=1)); nc,nm=cl.max()+1,me.max()+1
def mean(v,idx,n): s=np.zeros((n,v.shape[1])); np.add.at(s,idx,v); return s/np.maximum(np.bincount(idx,minlength=n),1)[:,None]
lr=lambda a:np.where(a>0,a,.01*a)
def original(W):
    c,m,x=W['hetro_embedding.embeds.client.weight'][:nc],W['hetro_embedding.embeds.merchant.weight'][:nm],X
    for l in range(2):
        if l: c,m,x=lr(c),lr(m),lr(x)
        g=lambda r,s:W[f'layers.{l}.mods.{r}.fc_{s}'].T if s!='b' else W[f'layers.{l}.mods.{r}.fc_self.bias']
        x2=c[cl]@g('buy','neigh.weight')+x@g('buy','self.weight')+g('buy','b')+m[me]@g('sell','neigh.weight')+x@g('sell','self.weight')+g('sell','b')
        c2=mean(x,cl,nc)@g('bought','neigh.weight')+c@g('bought','self.weight')+g('bought','b'); m2=mean(x,me,nm)@g('issued','neigh.weight')+m@g('issued','self.weight')+g('issued','b')
        c,m,x=c2,m2,x2
    return x,x@W['layers.2.weight'].T+W['layers.2.bias']
S={k:v for k,v in W.items() if not k.startswith('layers.1.mods.bought') and not k.startswith('layers.1.mods.issued')}
for l in range(2):
    for s in ('weight','bias'): S[f'layers.{l}.mods.buy.fc_self.{s}']=S[f'layers.{l}.mods.buy.fc_self.{s}']+S.pop(f'layers.{l}.mods.sell.fc_self.{s}')
def smaller(S):
    c,m,x=S['hetro_embedding.embeds.client.weight'][:nc],S['hetro_embedding.embeds.merchant.weight'][:nm],X
    G=lambda l,r,s:S[f'layers.{l}.mods.{r}.fc_{s}']
    c1=mean(x,cl,nc)@G(0,'bought','neigh.weight').T+c@G(0,'bought','self.weight').T+G(0,'bought','self.bias'); m1=mean(x,me,nm)@G(0,'issued','neigh.weight').T+m@G(0,'issued','self.weight').T+G(0,'issued','self.bias')
    for l in range(2):
        x=c[cl]@G(l,'buy','neigh.weight').T+m[me]@G(l,'sell','neigh.weight').T+x@G(l,'buy','self.weight').T+G(l,'buy','self.bias')
        if l==0: c,m,x=lr(c1),lr(m1),lr(x)
    return x,x@S['layers.2.weight'].T+S['layers.2.bias']
A,B=original(W),smaller(S); n0,n1=sum(v.size for v in W.values()),sum(v.size for v in S.values())
print('parameters',n0,'->',n1,'removed',n0-n1,'%.1f %%'%(100*(n0-n1)/n0)); print('largest difference: 64 numbers of a transaction %.2g of %.3g, prediction %.2g of %.3g'%(abs(A[0]-B[0]).max(),abs(A[0]).max(),abs(A[1]-B[1]).max(),abs(A[1]).max()))
