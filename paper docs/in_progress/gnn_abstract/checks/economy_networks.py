"""Networks for trade, supply chains and finance: layers as in the public codes, formulas that fix the redundant
parameters, and two tests in double precision.
  python3 economy_networks.py formula   the formulas at full size: change of the output and number of fixed entries
  python3 economy_networks.py rank      the rank of the Jacobian of small versions
States are rows, matrices act from the right."""
import sys, math, numpy as np, torch
torch.set_default_dtype(torch.float64); F = torch.nn.functional; EPS = 1e-5
def mat(*s): return torch.randn(*s)/math.sqrt(s[0]) if len(s) > 1 else torch.randn(*s)*.5
def draw(shapes):                                               # gains near 1 and small offsets, so that most units switch on and off
    name = lambda k: k.rstrip('0123456789'); gain, off = ('g', 'ug', 'ng', 'gs', 'gd', 'gp'), ('o', 'uo', 'no', 'os', 'od', 'op')
    return {k: 1+.3*torch.randn(*s) if name(k) in gain and len(s) == 1 else .2*torch.randn(*s) if name(k) in off and len(s) == 1 else mat(*s) for k, s in shapes.items()}
def size(p): return sum(v.numel() for v in p.values())
def ln(y): y = y-y.mean(-1, keepdim=True); return y/torch.sqrt((y**2).mean(-1, keepdim=True)+EPS)
def collect(v, to, n): return torch.zeros(n, v.shape[1]).index_add(0, to, v)
def attention(s, to, n):
    m = torch.full((n, s.shape[1]), -1e30).scatter_reduce(0, to[:, None].expand_as(s), s, 'amax').detach()
    e = torch.exp(s-m[to]); return e/collect(e, to, n)[to]
def edges(n, e): a, b = torch.randint(0, n, (e,)), torch.randint(0, n, (e,)); k = a != b; return a[k], b[k]
def big(w, dim): return w.abs().amax(dim)                     # largest entry of each column (dim 0) or row (dim 1)

class Net:
    centre = False
    def act(s, p, k, z, f=F.relu):                              # before a rank test, bias k is moved once so that every unit switches
        if s.centre: m = z.detach().median(0).values+.3*z.detach().std(0)*torch.randn(z.shape[1]); p[k] = p[k]-m; z = z-m
        return f(z)

# ------------------------------------------------------------ xFraud, conv_name 'het-emb' (eBay/xFraud, glib/pyg)
class XFraud(Net):
    full = dict(f=480, H=8, c=50, L=6, nt=5, ne=9); small = [dict(f=3, H=2, c=2, L=2, nt=3, ne=10), dict(f=4, H=2, c=3, L=2, nt=2, ne=5), dict(f=4, H=2, c=2, L=3, nt=2, ne=5), dict(f=9, H=2, c=2, L=2, nt=3, ne=5)]
    def __init__(s, f, H, c, L, nt, ne): s.f, s.H, s.c, s.L, s.nt, s.ne, s.d = f, H, c, L, nt, ne, H*c
    def shapes(s):
        o = {}
        for l in range(s.L):
            a = s.d if l else s.f
            o.update({f'Q{l}': (a, s.d), f'K{l}': (a, s.d), f'V{l}': (a, s.d), f'q{l}': (s.d,), f'k{l}': (s.d,), f'b{l}': (s.d,), f'N{l}': (s.nt, a), f'E{l}': (s.ne, a), f'g{l}': (s.d,), f'o{l}': (s.d,)})
        o.update(U=(s.f+s.d, s.d), u=(s.d,), ug=(s.d,), uo=(s.d,), R=(s.d, 2), r=(2,)); return o
    def data(s, big_=False):
        n = 12 if big_ else 8; ty = torch.randint(0, s.nt, (n,)); a, b = edges(n, 3*n); et = torch.randint(1, s.ne, (len(a),)); i = torch.arange(n)
        return n, torch.randn(n, s.f), ty, torch.cat([a, i]), torch.cat([b, i]), torch.cat([et, torch.zeros(n, dtype=torch.long)])
    def run(s, p, D):                                             # the code adds the table N0 to the features in place, so the readout sees them with it
        n, X, ty, a, b, et = D; x = X
        for l in range(s.L):
            x = x+p[f'N{l}'][ty]; y = x[a]+p[f'E{l}'][et]; h = lambda v: v.view(len(v), s.H, s.c).sum(-1)
            al = attention(F.leaky_relu(h((x@p[f'Q{l}'])*p[f'q{l}'])[b]+h((y@p[f'K{l}'])*p[f'k{l}']), .2), b, n)
            x = s.act(p, f'o{l}', ln(collect((y@p[f'V{l}'])*al.repeat_interleave(s.c, 1), b, n)+p[f'b{l}'])*p[f'g{l}']+p[f'o{l}'])
        z = torch.cat([X+p['N0'][ty], torch.tanh(x)], 1); return torch.log_softmax(s.act(p, 'uo', ln(z@p['U']+p['u'])*p['ug']+p['uo'])@p['R']+p['r'], 1)
    def reduce(s, p):
        p = {k: v.clone() for k, v in p.items()}
        for l in range(s.L):
            a = s.d if l else s.f
            for W, w in (('Q', 'q'), ('K', 'k')):             # only H mixtures of the queries and of the keys are used
                M = ((p[W+str(l)]*p[w+str(l)]).view(a, s.H, s.c)).sum(-1); p[W+str(l)] = torch.zeros(a, s.d); p[W+str(l)][:, ::s.c] = M; e = torch.zeros(s.d); e[::s.c] = 1; p[w+str(l)] = e
            p[f'b{l}'] = p[f'b{l}']-p[f'b{l}'][-1]            # a common shift before the normalization
            if l < s.L-1:                                     # units: the largest gain is not the right choice for a single gain, so the gain becomes 1 or -1
                g = p[f'g{l}'].abs(); p[f'g{l}'] = p[f'g{l}']/g; p[f'o{l}'] = p[f'o{l}']/g; m = l+1
                for W in 'QKV': p[W+str(m)] = g[:, None]*p[W+str(m)]
                for T in 'NE': p[T+str(m)] = p[T+str(m)]/g
        for l in range(s.L):                                  # shifts t and w of the two tables: the values change by a constant, and each score by 0
            H = s.H; a = p[f'N{l}'].shape[1]; q, k = p[f'Q{l}'][:, ::s.c], p[f'K{l}'][:, ::s.c]; t = -p[f'N{l}'][0].clone(); u = t-p[f'E{l}'][0]
            u[:H] = torch.linalg.solve(k[:H].T, -(t@q)-u[H:]@k[H:]); p[f'N{l}'] = p[f'N{l}']+t; p[f'E{l}'] = p[f'E{l}']+u-t
            p[f'N{l}'][0] = 0; p[f'E{l}'][0, H:] = 0; p[f'b{l}'] = p[f'b{l}']-u@p[f'V{l}']; p[f'b{l}'] = p[f'b{l}']-p[f'b{l}'][-1]
            if l == 0: p['u'] = p['u']-t@p['U'][:a]
            for T, M in ((f'E{l}', (p[f'V{l}'], k)),):        # parts of the other rows that no matrix reads
                M = torch.cat(M, 1); m = a-M.shape[1]
                if m > 0: O = torch.linalg.qr(M, mode='complete')[0][:, -m:]; p[T][1:] = p[T][1:]-torch.linalg.solve(O[:m].T, p[T][1:, :m], left=False)@O.T; p[T][1:, :m] = 0
        p['U'] = p['U']-p['U'][:, -1:]; p['u'] = p['u']-p['u'][-1]
        g = p['ug'].abs(); p['ug'] = p['ug']/g; p['uo'] = p['uo']/g; p['R'] = g[:, None]*p['R']; p['R'] = p['R']-p['R'][:, -1:]; p['r'] = p['r']-p['r'][-1]; return p
    def count(s):
        r = 0
        for l in range(s.L): a = s.d if l else s.f; r += 2*(a*(s.d-s.H)+s.d)+1+2*a-s.H+(s.ne-1)*max(a-s.d-s.H, 0)
        return r+(s.L-1)*s.d+(s.f+s.d+1)+2*s.d+1

# ------------------------------------------------------------ HinSAGE of NVIDIA Morpheus; output: the last state of the payments and the prediction
class Morpheus(Net):
    full = dict(f=111, h=64, nc=861, nm=482); small = [dict(f=3, h=2, nc=5, nm=4), dict(f=4, h=3, nc=6, nm=4), dict(f=3, h=4, nc=5, nm=5)]
    def __init__(s, f, h, nc, nm): s.f, s.h, s.nc, s.nm = f, h, nc, nm
    def shapes(s):
        o = dict(C=(s.nc, 1), M=(s.nm, 1)); h = s.h
        for l in range(2):
            i, j = (h, h) if l else (s.f, 1)
            o.update({f'{l}cp': (j, h), f'{l}pp1': (i, h), f'{l}b1': (h,), f'{l}mp': (j, h), f'{l}pp2': (i, h), f'{l}b2': (h,), f'{l}pc': (i, h), f'{l}cc': (j, h), f'{l}bc': (h,), f'{l}pm': (i, h), f'{l}mm': (j, h), f'{l}bm': (h,)})
        o.update(R=(h, 2), r=(2,)); return o
    def data(s, big_=False): n = 200 if big_ else 14; return torch.randint(0, s.nc, (n,)), torch.randint(0, s.nm, (n,)), torch.randn(n, s.f)
    def run(s, p, D):
        c, m, x = D; C, M = p['C'], p['M']
        avg = lambda v, i, n: collect(v, i, n)/torch.bincount(i, minlength=n).clamp(min=1)[:, None]
        for l in range(2):
            if l: C, M, x = (F.leaky_relu(v) for v in (C, M, x))
            q = {k[1:]: v for k, v in p.items() if k[0] == str(l)}
            C, M, x = (avg(x, c, s.nc)@q['pc']+C@q['cc']+q['bc'], avg(x, m, s.nm)@q['pm']+M@q['mm']+q['bm'],
                       C[c]@q['cp']+M[m]@q['mp']+x@q['pp1']+x@q['pp2']+q['b1']+q['b2'])
        return torch.cat([x, x@p['R']+p['r']], 1)
    def reduce(s, p):
        p = {k: v.clone() for k, v in p.items()}
        for k in ('1pc', '1cc', '1bc', '1pm', '1mm', '1bm'): p[k] = torch.zeros_like(p[k])     # never used
        for l in '01':
            for k in ('pp', 'b'): p[l+k+'1'] = p[l+k+'1']+p[l+k+'2']; p[l+k+'2'] = torch.zeros_like(p[l+k+'2'])
        for T, a, b, e in (('C', '0cp', '0cc', '0bc'), ('M', '0mp', '0mm', '0bm')):            # tables with one number in each row
            t = p[T][0, 0].clone(); p[T] = p[T]-t; p['0b1'] = p['0b1']+t*p[a][0]; p[e] = p[e]+t*p[b][0]
            g = p[T][1, 0].abs(); p[T] = p[T]/g; p[a] = p[a]*g; p[b] = p[b]*g
        for wr, rd in ((('0cp', '0mp', '0pp1', '0b1'), ('1pp1',)), (('0pc', '0cc', '0bc'), ('1cp',)), (('0pm', '0mm', '0bm'), ('1mp',))):   # leaky ReLU units
            g = p[wr[-1]].abs(); g = torch.where(g > 0, g, torch.ones_like(g))
            for k in wr: p[k] = p[k]/g
            for k in rd: p[k] = g[:, None]*p[k]
        return p
    def count(s): return (s.f+1)*s.h+(s.h+1)*s.h+4*s.h**2+2*s.h+3*s.h+4

# ------------------------------------------------------------ R-GCN of NEXUS: inputs x = uB + c with k free numbers u
class Nexus(Net):
    full = dict(f=378, k=198, d=256, m=64, R=4); small = [dict(f=5, k=2, d=5, m=4, R=2), dict(f=6, k=3, d=4, m=5, R=3), dict(f=4, k=2, d=6, m=4, R=2)]
    def __init__(s, f, k, d, m, R):
        s.f, s.k, s.d, s.m, s.R = f, k, d, m, R; g = torch.Generator().manual_seed(7); s.B = torch.randn(k, f, generator=g); s.c = torch.randn(f, generator=g)
    def shapes(s):
        d, m = s.d, s.m; o = dict(A=(s.f, d), a=(d,))
        for l in range(2): o.update({f'W{l}{r}': (d, d) for r in range(s.R+2)}); o.update({f'b{l}': (d,), f'g{l}': (d,), f'o{l}': (d,)})
        o.update(U=(d, m), u=(m,), ug=(m,), uo=(m,), R=(m, 1), r=(1,)); return o
    def data(s, big_=False): n = 10; A = (torch.rand(s.R, n, n) < .25).double(); return torch.randn(n, s.k)@s.B+s.c, A/A.sum(-1, keepdim=True).clamp(min=1)
    def run(s, p, D):
        x, A = D; x = x@p['A']+p['a']
        for l in range(2):
            y = x@p[f'W{l}{s.R}']+x@p[f'W{l}{s.R+1}']+p[f'b{l}']
            for r in range(s.R): y = y+A[r]@x@p[f'W{l}{r}']
            x = F.gelu(ln(y)*p[f'g{l}']+p[f'o{l}'])
        return F.gelu(ln(x@p['U']+p['u'])*p['ug']+p['uo'])@p['R']+p['r']
    def reduce(s, p):
        p = {k: v.clone() for k, v in p.items()}; d, j = s.d, s.k+1; assert j <= d
        Z = torch.cat([s.B@p['A'], (s.c@p['A']+p['a'])[None]])                                 # the first state is [u, 1]Z
        for r in range(s.R+2): M = Z@p[f'W0{r}']; p[f'W0{r}'] = torch.zeros(d, d); p[f'W0{r}'][:j] = M
        A = torch.zeros(s.f, d); A[:, :s.k] = torch.linalg.pinv(s.B); a = torch.zeros(d); a[:s.k] = -(s.c@A)[:s.k]; a[s.k] = 1; p['A'], p['a'] = A, a   # fixed numbers
        for l in range(2): p[f'W{l}{s.R}'] = p[f'W{l}{s.R}']+p[f'W{l}{s.R+1}']; p[f'W{l}{s.R+1}'] = torch.zeros(d, d)
        p[f'W0{s.R}'][s.k] = p[f'W0{s.R}'][s.k]+p['b0']; p['b0'] = torch.zeros(d)
        for k in [f'W{l}{r}' for l in range(2) for r in range(s.R+1)]+['U']: p[k] = p[k]-p[k][:, -1:]
        for k in ('b1', 'u'): p[k] = p[k]-p[k][-1]
        return p
    def count(s): d, j, R = s.d, s.k+1, s.R; return (s.f+1)*d+d*d+(R+1)*(d-j)*d+d+(R+1)*j+d*d+(R+1)*d+1+d+1

# ------------------------------------------------------------ GDES: cosine of suppliers and customers, and of their places
class Gdes(Net):
    full = dict(f=3584, d=512, B=4096); small = [dict(f=3, d=3, B=6), dict(f=4, d=3, B=8), dict(f=5, d=4, B=7), dict(f=6, d=4, B=9)]
    def __init__(s, f, d, B): s.f, s.d, s.B = f, d, B                                           # B: batch size, each place in the batch has a trained number
    def shapes(s): f, d = s.f, s.d; return dict(lam=(s.B,), g=(f,), o=(f,), W=(f, d), w=(d,), W1=(d, d), b1=(d,), W2=(d, d), b2=(d,), V=(f, d), v=(d,))
    def data(s, big_=False):
        n = 16; A = (torch.rand(n, n) < .2).double(); S = []
        for M in (A, A.T): M = M*(1-torch.eye(n))+torch.eye(n); q = M.sum(0); S.append((M/torch.sqrt(q)[None]/torch.sqrt(q)[:, None]).T)
        return torch.randn(n, s.f), torch.randn(n, s.f), *S, torch.randint(0, n, (s.B,)), torch.randint(0, n, (s.B,)), torch.randn(s.B)
    def run(s, p, D):
        X, Y, S, T, i, j, known = D; x = (X*p['g']+p['o'])@p['W']+p['w']; u = F.normalize
        L = F.leaky_relu; g = lambda S: u(s.act(p, 'b2', S@s.act(p, 'b1', S@x@p['W1']+p['b1'], L)@p['W2']+p['b2'], L), dim=1); z = u(Y@p['V']+p['v'], dim=1)
        return known+p['lam']-(g(S)[i]*g(T)[j]).sum(1)/(z[i]*z[j]).sum(1)                          # as in the code, with alpha = 1/2
    def reduce(s, p):
        p = {k: v.clone() for k, v in p.items()}
        p['w'] = p['w']+p['o']@p['W']; p['W'] = p['g'][:, None]*p['W']; p['g'], p['o'] = torch.ones(s.f), torch.zeros(s.f)
        q = p['b2'].abs().max(); p['W2'], p['b2'] = p['W2']/q, p['b2']/q
        g = big(p['W2'], 1); p['W2'] = p['W2']/g[:, None]; p['W1'] = p['W1']*g; p['b1'] = p['b1']*g
        p['W'], p['w'] = p['W']@p['W1'], p['w']@p['W1']; p['W1'] = torch.eye(s.d)
        k = min(s.f, s.d); Q, _ = torch.linalg.qr(p['V'][:k].T, mode='complete'); p['V'] = p['V']@Q; p['v'] = p['v']@Q; q = p['V'][0, 0].abs(); p['V'], p['v'] = p['V']/q, p['v']/q
        p['V'][:k] = torch.tril(p['V'][:k]); return p
    def count(s): d = s.d; return 2*s.f+d*d+d+2+sum(d-1-i for i in range(min(s.f, d)))

# ------------------------------------------------------------ RSR, relational part, implicit strengths, as in relation_rank_lstm.py
class Rsr(Net):
    full = dict(U=64, K=43); small = [dict(U=3, K=4), dict(U=5, K=6), dict(U=4, K=3)]
    def __init__(s, U, K): s.U, s.K = U, K
    def shapes(s): U = s.U; return dict(w=(s.K, 1), b=(1,), h=(U, 1), hb=(1,), t=(U, 1), tb=(1,), o=(2*U, 1), ob=(1,))
    def data(s, big_=False): n = 60 if big_ else 12; R = (torch.rand(n, n, s.K) < .15).double(); return torch.randn(n, s.U), R, torch.where(R.sum(-1) > 0, 0., -1e9)
    def run(s, p, D):
        E, R, M = D; a = lambda x: F.leaky_relu(x, .2)
        W = a(E@p['h']+p['hb'])+a(E@p['t']+p['tb']).T+a(R@p['w']+p['b'])[..., 0]+M; return a(torch.cat([E, torch.softmax(W, 0)@E], 1)@p['o']+p['ob'])
    def reduce(s, p): p = {k: v.clone() for k, v in p.items()}; p['t'] = torch.zeros(s.U, 1); p['tb'] = torch.zeros(1); return p
    def count(s): return s.U+1

# ------------------------------------------------------------ IBM/Multi-GNN, class GINe with edge updates; T = 2: also reverse edges and marked accounts (Multi-GIN)
class MultiGin(Net):
    full = dict(h=66, e=6, m1=50, m2=25, L=2, T=2); small = [dict(h=3, e=2, m1=2, m2=3, L=2, T=2), dict(h=3, e=1, m1=4, m2=3, L=2, T=2), dict(h=2, e=3, m1=5, m2=4, L=2, T=1), dict(h=4, e=2, m1=3, m2=3, L=2, T=1), dict(h=3, e=1, m1=5, m2=3, L=2, T=1)]
    def __init__(s, h, e, m1, m2, L, T): s.h, s.e, s.m1, s.m2, s.L, s.T = h, e, m1, m2, L, T; g = torch.Generator().manual_seed(3); s.mu = torch.randn(L, h, generator=g)*.3; s.sd = torch.rand(L, h, generator=g)+.7
    def shapes(s):
        h = s.h; o = dict(N=(s.T, h), n=(h,)); o.update({k+str(l): (h,) for l in range(s.L) for k in 'go'})
        for t in ('', 'r')[:s.T]:                                                              # r: the reverse edges
            o.update({t+'E': (s.e, h), t+'e': (h,), t+'U': (3*h, s.m1), t+'u': (s.m1,), t+'V': (s.m1, s.m2), t+'v': (s.m2,), t+'R': (s.m2, 2), t+'r': (2,)})
            for l in range(s.L): o.update({f'{t}P{l}': (h, h), f'{t}p{l}': (h,), f'{t}A{l}': (h, h), f'{t}a{l}': (h,), f'{t}B{l}': (h, h), f'{t}b{l}': (h,), f'{t}C{l}': (3*h, h), f'{t}c{l}': (h,), f'{t}D{l}': (h, h), f'{t}d{l}': (h,)})
        return o
    def data(s, big_=False):
        n, m = (40, 200) if big_ else (8, 18); X = torch.zeros(n, s.T)                          # the account feature is a constant, and the code normalizes it to 0
        if s.T == 2: X[:, 1] = (torch.rand(n) < .5).double()
        return n, torch.randint(0, n, (m,)), torch.randint(0, n, (m,)), torch.randn(m, s.e), X
    def run(s, p, D):
        n, a, b, E, X = D; r = F.relu; S = ('', 'r')[:s.T]; ends = {'': (a, b), 'r': (b, a)}
        if s.centre: p['n'] = -p['n'].abs()-(p['N'][1].abs() if s.T == 2 else 0)*1.2            # accounts start below 0, so that the last ReLU cuts some of them
        x = X@p['N']+p['n']; e = {t: E@p[t+'E']+p[t+'e'] for t in S}
        for l in range(s.L):
            i = str(l); y = 0
            for t in S:
                f, g = ends[t]; y = y+s.act(p, t+'a'+i, (collect(s.act(p, t+'p'+i, x[f]+e[t]@p[t+'P'+i]+p[t+'p'+i]), g, n)+x)@p[t+'A'+i]+p[t+'a'+i])@p[t+'B'+i]+p[t+'b'+i]
            x = (x+s.act(p, 'o'+i, (y/s.T-s.mu[l])/s.sd[l]*p['g'+i]+p['o'+i]))/2
            for t in S[:1 if l == s.L-1 else 2]: f, g = ends[t]; e[t] = e[t]+(s.act(p, t+'c'+i, torch.cat([x[f], x[g], e[t]], 1)@p[t+'C'+i]+p[t+'c'+i])@p[t+'D'+i]+p[t+'d'+i])/2
        z = torch.cat([r(x[a]), r(x[b]), e['']], 1); return torch.log_softmax(s.act(p, 'v', s.act(p, 'u', z@p['U']+p['u'])@p['V']+p['v'])@p['R']+p['r'], 1)
    def reduce(s, p):
        p = {k: v.clone() for k, v in p.items()}; h, L, T = s.h, s.L, s.T; S = ('', 'r')[:T]
        p['N'][0] = 0                                                                          # multiplies 0
        if T == 2:                                                                             # the last update and the readout of the reverse edges
            for k in ['r'+k+str(L-1) for k in 'CcDd']+['r'+k for k in 'UuVvRr']: p[k] = torch.zeros_like(p[k])
        q = p['n'].abs(); p['n'], p['N'] = p['n']/q, p['N']/q                                  # one scale for each number of the account states
        for l in range(L):
            i = str(l); g = p['g'+i]/q; c = T*(s.mu[l]-s.mu[l]*g+p['o'+i]*s.sd[l]/q); p['g'+i], p['o'+i] = torch.ones(h), torch.zeros(h)
            for t in S: p[t+'P'+i], p[t+'p'+i] = p[t+'P'+i]/q, p[t+'p'+i]/q; p[t+'A'+i] = q[:, None]*p[t+'A'+i]; p[t+'B'+i] = p[t+'B'+i]*g; c = c+p[t+'b'+i]*g; p[t+'b'+i] = torch.zeros(h); p[t+'C'+i][:2*h] = torch.cat([q, q])[:, None]*p[t+'C'+i][:2*h]
            p['b'+i] = c
        p['U'][:2*h] = torch.cat([q, q])[:, None]*p['U'][:2*h]
        for t in S:
            last = L-1 if t else L                                                             # reverse edges: the last update is not used
            def shift(v, l0):                                                                  # the payment states lose the constant v from layer l0 on
                for l in range(l0, L): p[f'{t}p{l}'] = p[f'{t}p{l}']+v@p[f'{t}P{l}']
                for l in range(l0, last): p[f'{t}c{l}'] = p[f'{t}c{l}']+v@p[f'{t}C{l}'][2*h:]
                if not t: p['u'] = p['u']+v@p['U'][2*h:]
            shift(p[t+'e'], 0); p[t+'e'] = torch.zeros(h)
            for l in range(last): v = p[f'{t}d{l}']/2; p[f'{t}d{l}'] = torch.zeros(h); shift(v, l+1)
            if T == 1:                                                                         # all accounts start with the same row n, so the messages of layer 0 have scales of their own
                n = p['n']; w = n+p['p0']; g = w.abs(); A = p['A0']
                p['P0'] = p['P0']/g; p['p0'] = torch.sign(w)-n; p['A0'] = g[:, None]*A; p['a0'] = p['a0']+n@A-n@p['A0']
            G = p[t+'P1'].clone(); J = torch.linalg.inv(G); p[t+'E'] = p[t+'E']@G              # basis of the payment states
            for l in range(L): p[f'{t}P{l}'] = J@p[f'{t}P{l}']
            for l in range(last): p[f'{t}C{l}'][2*h:] = J@p[f'{t}C{l}'][2*h:]; p[f'{t}D{l}'] = p[f'{t}D{l}']@G
            p[t+'P1'] = torch.eye(h); E = p[t+'E']; k = min(s.e, h)
            if not t: p['U'][2*h:] = J@p['U'][2*h:]
            if k < h:                                                                          # layer 0 reads only the s.e mixtures E of the payment features
                low = lambda M: torch.cat([torch.linalg.solve(E[:, :k], E@M), torch.zeros(h-k, M.shape[1])])
                p[t+'P0'] = low(p[t+'P0']); p[t+'C0'][2*h:] = low(p[t+'C0'][2*h:])
            if not t and s.m1 < h: U, D = p['U'][2*h:], p[f'D{L-1}']; p[f'D{L-1}'] = torch.cat([torch.linalg.solve(U[:s.m1], D@U, left=False), torch.zeros(h, h-s.m1)], 1)   # only s.m1 mixtures of the last update are read
            for w, c, rd in [(f'{t}A{l}', f'{t}a{l}', f'{t}B{l}') for l in range(L)]+[(f'{t}C{l}', f'{t}c{l}', f'{t}D{l}') for l in range(last)]+([] if t else [('U', 'u', 'V'), ('V', 'v', 'R')]):
                g = big(p[w], 0); p[w], p[c] = p[w]/g, p[c]/g; p[rd] = g[:, None]*p[rd]
        p['R'] = p['R']-p['R'][:, -1:]; p['r'] = p['r']-p['r'][-1]; return p
    def count(s):
        h, L, T, m, k = s.h, s.L, s.T, s.m1, s.m2; n = (2+(1+2*T)*L+(T == 1))*h+T*(h*h+2*h*max(h-s.e, 0))+(2*L+1)*h+h*max(h-m, 0)+m+2*k+1
        return n+(T == 2)*((2*L-1)*h+(3*h*h+h)+(h*h+h)+(3*h*m+m)+(m*k+k)+(2*k+2))

# ------------------------------------------------------------ SC-TGN: messages, gated memory, two attention layers, two decoders
class ScTgn(Net):
    full = dict(d=500, e=500, T=100, m=1, n=169); small = [dict(d=2, e=4, T=2, m=1, n=5), dict(d=3, e=6, T=1, m=1, n=5), dict(d=2, e=8, T=1, m=1, n=4)]
    def __init__(s, d, e, T, m, n): s.d, s.e, s.T, s.m, s.n, s.D = d, e, T, m, n, 3*d+T+m; g = torch.Generator().manual_seed(5); s.mu = torch.randn(e, generator=g)*.3; s.sd = torch.rand(e, generator=g)+.7
    def shapes(s):
        d, e, D = s.d, s.e, s.D; o = dict(M=(s.n, d), t=(1, s.T), tb=(s.T,))
        for k in 'sdp': o.update({'W'+k: (D, D), 'b'+k: (D,), 'g'+k: (D,), 'o'+k: (D,)})
        for k in 'rzn': o.update({'I'+k: (D, d), 'H'+k: (d, d), 'i'+k: (d,), 'h'+k: (d,)})
        for l, a in (('1', d), ('2', e)): o.update({l+'Q': (a, e), l+'q': (e,), l+'K': (a, e), l+'k': (e,), l+'V': (a, e), l+'v': (e,), l+'E': (s.T+s.m, e), l+'S': (a, e), l+'s': (e,)})
        o.update(ng=(e,), no=(e,))
        for k in 'LA': o.update({k+'W': (3*e, e), k+'b': (e,), k+'R': (e, 1), k+'r': (1,)})
        return o
    def data(s, big_=False):
        n, c = s.n, 3*s.n; tr = lambda: (torch.randint(0, n, (c,)), torch.randint(0, n, (c,)), torch.randint(0, n, (c,)), 3*torch.randn(c, 1), torch.randn(c, s.m))
        a, b = edges(n, 3*n); k = b > 0                                                        # node 0 has no neighbor
        return [tr() for _ in range(2)], (a[k], b[k], 3*torch.randn(int(k.sum()), 1), torch.randn(int(k.sum()), s.m)), tr()[:3]
    def run(s, p, D):
        steps, (a, b, t, raw), (x, y, z) = D; n, h = s.n, s.e//2; M = p['M']; time = lambda t: torch.cos(t@p['t']+p['tb'])
        for S, B, P, t0, r0 in steps:
            inp = torch.cat([M[S], M[B], M[P], r0, time(t0)], 1); msg, cnt = 0, 0
            for k, i in zip('sdp', (S, B, P)): msg = msg+collect(s.act(p, 'o'+k, ln(inp@p['W'+k]+p['b'+k])*p['g'+k]+p['o'+k]), i, n); cnt = cnt+torch.bincount(i, minlength=n)
            msg = msg/cnt.clamp(min=1)[:, None]
            r = torch.sigmoid(msg@p['Ir']+p['ir']+M@p['Hr']+p['hr']); u = torch.sigmoid(msg@p['Iz']+p['iz']+M@p['Hz']+p['hz'])
            new = (1-u)*torch.tanh(msg@p['In']+p['in']+r*(M@p['Hn']+p['hn']))+u*M; M = torch.where(cnt[:, None] > 0, new, M)
        E = torch.cat([time(t), raw], 1)
        def conv(l, x):
            w = E@p[l+'E']; q = x@p[l+'Q']+p[l+'q']; k = x[a]@p[l+'K']+p[l+'k']+w; v = x[a]@p[l+'V']+p[l+'v']+w; H = lambda w: w.view(len(w), 2, h)
            return collect(v*attention((H(q[b])*H(k)).sum(-1)/math.sqrt(h), b, n).repeat_interleave(h, 1), b, n)+x@p[l+'S']+p[l+'s']
        h_ = conv('2', s.act(p, 'no', (conv('1', M)-s.mu)/s.sd*p['ng']+p['no'])); w = torch.cat([h_[x], h_[y], h_[z]], 1)
        return torch.cat([s.act(p, k+'b', w@p[k+'W']+p[k+'b'])@p[k+'R']+p[k+'r'] for k in 'LA'], 1)
    def reduce(s, p):
        p = {k: v.clone() for k, v in p.items()}; d, e, h = s.d, s.e, s.e//2
        for k in 'sdp': p['W'+k] = p['W'+k]-p['W'+k][:, -1:]; p['b'+k] = p['b'+k]-p['b'+k][-1]
        g = p['gs'].abs()                                                                      # units of the messages
        for k in 'sdp': p['g'+k], p['o'+k] = p['g'+k]/g, p['o'+k]/g
        for k in 'rzn': p['I'+k] = g[:, None]*p['I'+k]
        for k in 'rz': p['i'+k] = p['i'+k]+p['h'+k]; p['h'+k] = torch.zeros(d)
        for l in '12': p[l+'k'] = torch.zeros(e)                                               # a key bias shifts all scores of a node
        g = p['ng']; c = s.mu+(p['1s']-s.mu)*g+p['no']*s.sd                                    # gains and offsets of the batch normalization
        for k in ('1K', '1V', '1v', '1E', '1S'): p[k] = p[k]*g
        p['1Q'], p['1q'] = p['1Q']/g, p['1q']/g; p['1s'] = c; p['ng'], p['no'] = torch.ones(e), torch.zeros(e)
        g = big(p['1S'], 0)                                                                    # units behind it
        for k in ('1K', '1V', '1v', '1E', '1S'): p[k] = p[k]/g
        p['1Q'], p['1q'] = p['1Q']*g, p['1q']*g; p['1s'] = s.mu+(p['1s']-s.mu)/g
        for k in ('2Q', '2K', '2V', '2S'): p[k] = g[:, None]*p[k]
        for k in 'LA': p[k+'b'] = p[k+'b']+torch.cat([p['2s']]*3)@p[k+'W']
        p['2s'] = torch.zeros(e)                                                               # the last state: one basis for each head
        for j in range(2):
            i = slice(j*h, (j+1)*h); J = p['2S'][i, i].clone(); G = torch.linalg.inv(J)
            for k in ('2K', '2V', '2E', '2S'): p[k][:, i] = p[k][:, i]@G
            p['2v'][i] = p['2v'][i]@G; p['2Q'][:, i] = p['2Q'][:, i]@J.T; p['2q'][i] = p['2q'][i]@J.T; p['2S'][i, i] = torch.eye(h)
            for k in 'LA':
                for o in range(3): r = slice(o*e+j*h, o*e+(j+1)*h); p[k+'W'][r] = J@p[k+'W'][r]
        for k in 'LA': g = big(p[k+'W'], 0); p[k+'W'], p[k+'b'] = p[k+'W']/g, p[k+'b']/g; p[k+'R'] = g[:, None]*p[k+'R']
        c = h-(s.T+s.m)                                                                        # queries and keys: bases that leave the edge vectors unchanged
        for l in '12':
            for j in range(2 if c > 0 else 0):
                i = slice(j*h, (j+1)*h); E = p[l+'E'][:, i]; K = p[l+'K'][:, i]; M = torch.linalg.solve(torch.cat([E, K[:c]]), torch.cat([E, torch.eye(h)[:c]]))
                p[l+'K'][:, i] = K@M; p[l+'K'][:c, i] = torch.eye(h)[:c]; R = torch.linalg.inv(M).T; p[l+'Q'][:, i] = p[l+'Q'][:, i]@R; p[l+'q'][i] = p[l+'q'][i]@R
        return p
    def count(s): d, e, h = s.d, s.e, s.e//2; return 2*h*h+2*d+8*e+4*s.D+3+2*e*max(h-s.T-s.m, 0)

# ------------------------------------------------------------ message network of Lone and Karanjkar: five layers of 128 ReLU units
class Surrogate(Net):
    full = dict(i=80, w=128, L=5); small = [dict(i=3, w=4, L=3), dict(i=4, w=4, L=4), dict(i=4, w=5, L=5)]
    def __init__(s, i, w, L): s.i, s.w, s.L = i, w, L
    def shapes(s): o = {}; [o.update({f'W{l}': (s.w if l else s.i, s.w), f'b{l}': (s.w,)}) for l in range(s.L)]; o.update(R=(s.w, 5), r=(5,)); return o
    def data(s, big_=False): return torch.randn(40, s.i)*2, torch.randint(0, 25, (40,))
    def run(s, p, D):                                                                          # R: the first matrix of the decoder, with 5 outputs
        x, to = D
        for l in range(s.L): x = s.act(p, f'b{l}', x@p[f'W{l}']+p[f'b{l}'])
        return collect(x, to, 25)@p['R']+p['r']
    def reduce(s, p):
        p = {k: v.clone() for k, v in p.items()}
        for l in range(s.L): g = big(p[f'W{l}'], 0); p[f'W{l}'], p[f'b{l}'] = p[f'W{l}']/g, p[f'b{l}']/g; n = f'W{l+1}' if l < s.L-1 else 'R'; p[n] = g[:, None]*p[n]
        return p
    def count(s): return s.L*s.w

ALL = [XFraud, Morpheus, Nexus, Rsr, Gdes, MultiGin, ScTgn, Surrogate]
def formula(C, k, big_=True):
    """change of the output under the formula, and the number of entries that stay the same when all parameters change a little"""
    N = C(**k); D = N.data(big_); torch.manual_seed(0); p = draw(N.shapes()); q = N.reduce(p); a, b = N.run(p, D), N.run(q, D)
    q2 = N.reduce({n: v+1e-5*torch.randn_like(v) for n, v in p.items()}); fixed = sum(int(((q[n]-q2[n]).abs() < 1e-15).sum()) for n in q)
    return size(p), fixed, N.count(), float((a-b).abs().max()/a.abs().max())
def jacobian_rank(C, k, seed, factor=2.5):
    N = C(**k); torch.manual_seed(seed); p = draw(N.shapes()); N.centre = True; N.run(p, N.data()); N.centre = False; names = list(p); th = torch.cat([p[n].flatten() for n in names]); sh = [p[n].shape for n in names]; sz = [p[n].numel() for n in names]
    def put(t): return {n: v.view(s) for n, v, s in zip(names, torch.split(t, sz), sh)}
    J = []; m = 0
    while m < factor*len(th):
        D = N.data(); j = torch.autograd.functional.jacobian(lambda t: N.run(put(t), D).flatten(), th, vectorize=True); J.append(j); m += len(j)
    J = torch.cat(J).numpy(); c = np.linalg.norm(J, axis=0); ok = c > 1e-12*c.max(); J = J[:, ok]/c[ok]; s = np.linalg.svd(J, compute_uv=False); r = int((s > 1e-10*s[0]).sum())
    return len(th), len(th)-r, s[r-1]/s[0], (s[r]/s[0] if r < len(s) else 0.)
if __name__ == '__main__':
    what = sys.argv[1:] or ['formula', 'rank']; pick = [C for C in ALL if C.__name__ in what] or ALL
    if 'formula' in what:
        for C in pick:
            for k in [C.full]+C.small: n, f, c, e = formula(C, k, k is C.full); print(f'{C.__name__:10s} {str(k):58s} parameters {n:>10,} fixed {f:>9,} count {c:>9,} {"ok" if f == c else "DIFFERENT"} share {100*c/n:5.1f} % change {e:.1e}', flush=True)
    if 'rank' in what:
        for C in pick:
            for k in C.small:
                best = None
                for seed in range(60):
                    r = jacobian_rank(C, k, seed); best = r if best is None or r[1] < best[1] else best
                    if best[1] <= C(**k).count(): break
                print(f'{C.__name__:10s} {str(k):58s} parameters {best[0]:5d} redundant {best[1]:4d} count {C(**k).count():4d} {"ok" if best[1] == C(**k).count() else "DIFFERENT"} singular values {best[2]:.0e} | {best[3]:.0e} ({seed+1} starts)', flush=True)
