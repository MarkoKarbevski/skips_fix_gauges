"""Small equilibrium networks with random weights: the equilibrium, its derivative in the weights by the implicit function theorem, and the number of redundant parameters that the paper predicts.

Rows are states: z has the shape (tokens, d).  A cell is a map f(z, x) with weights.  The state solves z = f(z, x), and the output is y = zD + e.
A cell is a chain of one or two sublayers, z -> F(z, x) or z -> z + F(z, x) or (1 - g)z + gF(z, x) with a gate g(z, x).  A sublayer is an MLP, an attention layer, or the sum of both.
Other cells: a GRU, two GRUs after each other, an LSTM, and z -> sigma(zW + xV + b).
Everything is in double precision.  Nothing is trained."""
import numpy as np, torch
torch.set_default_dtype(torch.float64)

ACT = {'tanh': torch.tanh, 'sigmoid': torch.sigmoid, 'relu': torch.relu, 'softplus': torch.nn.functional.softplus, 'gelu': lambda u: torch.nn.functional.gelu(u, approximate='tanh'), 'silu': torch.nn.functional.silu}


class Net:
    """cell: a list of sublayers, each a string of the parts 'mlp' and 'attention' joined by '+'.   skip: None, 'identity', 'learned', 'gate'
    d: width of the state, m: hidden units of an MLP, H heads of width k, din: entries of the input, dout: outputs
    norm: None, 'rms' (every sublayer is followed by RMSNorm without gains), 'layer' (LayerNorm with gains and shifts)
    form: None, or 'plain' z = sigma(zW + xV + b), or 'monotone', the same with W = (1 - m)I - A'A + B - B' (Winston and Kolter, 2020), or 'gru', 'two grus', 'lstm' with d hidden units"""
    def __init__(s, cell=('mlp',), d=3, m=6, din=4, dout=None, skip=None, act='tanh', biases=True, seed=1, H=2, k=2, norm=None, form=None, tokens=None, size=.35):
        s.cell, s.d, s.m, s.din, s.dout, s.skip, s.act, s.biases, s.H, s.k, s.norm, s.form = [c.split('+') for c in cell], d, m, din, dout or d + 1, skip, act, biases, H, k, norm, form
        s.sigma = ACT[act]; s.tokens = tokens or (2 if any('attention' in c for c in s.cell) else 1); s.shift = torch.zeros(d)
        g = torch.Generator().manual_seed(seed); r = lambda *a: torch.randn(*a, generator=g); P = {}
        s.read = slice(None)
        if form in ('gru', 'two grus', 'lstm'):
            for i in range(1 + (form == 'two grus')):
                for q in ('hifo' if form == 'lstm' else 'hgr'): P[f'U{q}{i}'], P[f'V{q}{i}'], P[f'b{q}{i}'] = r(d, d)*(size if q == 'h' else 1.)/d**.5, r(din, d)*.7, r(d)*.5      # candidate, then the gates
            if form == 'lstm': s.d, s.read = 2*d, slice(d, None)                             # the state is (c, h), and the output reads h
        elif form:
            if form == 'plain': P['W'] = r(d, d)*size/d**.5
            else: P['A'] = torch.eye(d)*.8 + r(d, d)*.2; P['B'] = r(d, d)*.2
            P['V'] = r(din, d); P['b'] = r(d)*.5
        else:
            last = max(i for i, c in enumerate(s.cell) if 'mlp' in c) if any('mlp' in c for c in s.cell) else None
            for i, c in enumerate(s.cell):
                if 'mlp' in c:
                    P[f'U{i}'], P[f'V{i}'], P[f'W{i}'] = r(d, m)*size, r(din, m)*.7, r(m, d)*size/m**.5
                    if biases: P[f'b{i}'], P[f'c{i}'] = r(m)*.7, r(d)*.1
                    if skip == 'identity' and i == last and not norm:                  # the normal form of Appendix A: the first d hidden units bring the state back
                        P[f'U{i}'][:, :d] = torch.eye(d); P[f'W{i}'][:d] = -torch.eye(d)
                        if biases: P[f'b{i}'][:d] = 0.; P[f'c{i}'] += {'tanh': 0., 'sigmoid': .5}.get(act, 2.)      # inside the range of the activation
                if 'attention' in c:
                    n = H*k; P[f'Q{i}'], P[f'K{i}'], P[f'Y{i}'], P[f'O{i}'] = r(d, n)*size, r(d, n)*size, r(d, n)*size, r(n, d)*size/n**.5*(.25 if skip == 'identity' else 1.)
                    for q in 'QKY': P[f'X{q}{i}'] = r(din, n)*.7
                if skip == 'learned': P[f'S{i}'] = r(d, d)*size/d**.5
                if skip == 'gate': P[f'Ug{i}'], P[f'Vg{i}'], P[f'bg{i}'] = r(d, d)/d**.5, r(din, d)*.7, r(d)*.5
                if norm == 'layer': P[f'g{i}'], P[f't{i}'] = 1 + .3*r(d), .3*r(d)
        P['D'] = r(d, s.dout)
        if biases: P['e'] = r(s.dout)
        s.P = P; s.normal = {k_: v.clone() for k_, v in P.items()}
        if not form and not norm and skip != 'gate': s.mix(g)
        s.shapes = [(k_, v.shape) for k_, v in s.P.items()]

    def mix(s, g):
        """random changes of basis, and random factors on the equation of a cell with one sublayer and an identity skip"""
        r = lambda n: torch.linalg.qr(torch.randn(n, n, generator=g))[0] @ torch.diag(.6 + .8*torch.rand(n, generator=g)); P = s.P; S = len(s.cell)
        same = s.skip == 'identity'; G = [r(s.d)]*S if same else [r(s.d) for _ in range(S)]; F = r(s.d) if same and S == 1 else None
        for i in range(S):                                                             # sublayer i reads state i and writes state i + 1, state S is state 0
            inv, out = torch.linalg.inv(G[i]), G[(i + 1) % S]
            for a in ('U', 'Q', 'K', 'Y'):
                if f'{a}{i}' in P: P[f'{a}{i}'] = inv @ P[f'{a}{i}']
            for a in ('W', 'O', 'c'):
                if f'{a}{i}' in P: P[f'{a}{i}'] = P[f'{a}{i}'] @ out if F is None else P[f'{a}{i}'] @ F
            if f'S{i}' in P: P[f'S{i}'] = inv @ P[f'S{i}'] @ out
        P['D'] = torch.linalg.inv(G[0]) @ P['D']; s.G, s.F = G, F

    def sub(s, P, i, z, x):
        y = 0.
        if 'mlp' in s.cell[i]: y = s.sigma(z @ P[f'U{i}'] + x @ P[f'V{i}'] + P.get(f'b{i}', 0.)) @ P[f'W{i}'] + P.get(f'c{i}', 0.)
        if 'attention' in s.cell[i]:
            T = z.shape[0]; q, k, v = ((z @ P[f'{a}{i}'] + x @ P[f'X{a}{i}']).reshape(T, s.H, s.k).transpose(0, 1) for a in 'QKY')
            y = y + (torch.softmax(q @ k.transpose(1, 2), -1) @ v).transpose(0, 1).reshape(T, s.H*s.k) @ P[f'O{i}']
        return y

    def gate(s, P, q, z, x): return torch.sigmoid(z @ P['U' + q] + x @ P['V' + q] + P['b' + q])

    def f(s, P, z, x):
        if s.form in ('gru', 'two grus'):
            for i in range(1 + (s.form == 'two grus')): g, r = s.gate(P, f'g{i}', z, x), s.gate(P, f'r{i}', z, x); z = (1 - g)*z + g*torch.tanh((r*z) @ P[f'Uh{i}'] + x @ P[f'Vh{i}'] + P[f'bh{i}'])
            return z
        if s.form == 'lstm':
            c, h = z.split(s.d//2, -1); c = s.gate(P, 'f0', h, x)*c + s.gate(P, 'i0', h, x)*torch.tanh(h @ P['Uh0'] + x @ P['Vh0'] + P['bh0']); return torch.cat([c, s.gate(P, 'o0', h, x)*torch.tanh(c)], -1)
        if s.form == 'plain': return s.sigma(z @ P['W'] + x @ P['V'] + P['b'])
        if s.form == 'monotone': A, B = P['A'], P['B']; return s.sigma(z @ (.5*torch.eye(s.d) - A.T @ A + B - B.T).T + x @ P['V'] + P['b'])
        for i in range(len(s.cell)):
            y = s.sub(P, i, z, x); z = y + z if s.skip == 'identity' else y + z @ P[f'S{i}'] if s.skip == 'learned' else z + s.gate(P, f'g{i}', z, x)*(y - z) if s.skip == 'gate' else y
            if s.norm == 'rms': z = z/(z.square().mean(-1, keepdim=True)).sqrt()
            if s.norm == 'layer': z = torch.nn.functional.layer_norm(z, (s.d,), eps=0.)*P[f'g{i}'] + P[f't{i}']
        return z

    def solve(s, X, steps=200):
        """Newton's method with step control for a batch of inputs.  Returns the states and which of them are equilibria"""
        g = lambda z, x: s.f(s.P, z, x) - z; G = torch.func.vmap(g); J = torch.func.vmap(torch.func.jacrev(g)); B, n = len(X), s.tokens*s.d
        z = torch.ones(B, s.tokens, s.d)*.1 if s.norm else torch.zeros(B, s.tokens, s.d); size = lambda r: r.reshape(B, -1).norm(dim=1)
        if s.norm:
            for _ in range(400): z = .5*z + .5*(z + G(z, X))
        last = [i for i, c in enumerate(s.cell) if 'mlp' in c]
        if s.skip == 'identity' and last and not s.norm and not s.form: z = -(X @ s.P[f'V{last[-1]}'][:, :s.d] + s.P.get(f'b{last[-1]}', torch.zeros(s.m))[:s.d]) @ s.G[0]      # the first d hidden units are at zero
        for _ in range(steps):
            r = G(z, X); now = size(r)
            if float(now.max()) < 1e-13: break
            step = torch.linalg.solve_ex(J(z, X).reshape(B, n, n), r.reshape(B, n, 1))[0].reshape(z.shape); step = step/(size(step)/2).clamp(min=1)[:, None, None]; t = torch.ones(B); done = torch.zeros(B, dtype=torch.bool); new = z.clone()
            for _ in range(40):
                w = z - t[:, None, None]*step; ok = (size(G(w, X)) <= (1 - 1e-4*t)*now) & ~done; new[ok] = w[ok]; done |= ok
                if bool(done.all()): break
                t = torch.where(done, t, t/2)
            z = new
        ok = (size(G(z, X)) < 1e-11) & (size(z) < 1e3); most = None                        # far outside, a closed gate looks like an equilibrium.  With gates the state is a mean of values that are bounded:
        if s.form in ('gru', 'two grus'): most = torch.ones(s.d)
        if s.skip == 'gate': most = torch.stack([s.P[f'W{i}'].abs().sum(0) + s.P[f'c{i}'].abs() for i in range(len(s.cell))]).amax(0)      # tanh is at most one
        return z, ok if most is None else ok & (z.abs() <= most).all(-1).all(-1)

    def flat(s): return torch.cat([v.reshape(-1) for v in s.P.values()])

    def unflat(s, t):
        out, at = {}, 0
        for k, shape in s.shapes: n = int(np.prod(shape)); out[k] = t[at:at + n].reshape(shape); at += n
        return out

    def output(s, P, z): return z[..., s.read] @ P['D'] + P.get('e', 0.)

    def inputs(s, n, seed=1, spread=1.5): return spread*torch.randn(n, s.tokens, s.din, generator=torch.Generator().manual_seed(seed))

    def jacobian(s, points=None, seed=1, spread=1.5, more=1):
        """the derivative of the outputs at the equilibria in all weights, by the implicit function theorem"""
        need = points or more*(int(2*len(s.flat())/(s.dout*s.tokens)) + 20); X = s.inputs(int(1.5*need) + 10, seed, spread); z, ok = s.solve(X); X, z = X[ok][:need], z[ok][:need]
        if len(X) < need: raise ValueError(f'only {len(X)} equilibria')
        return s.jacobian_at(X, z)

    def jacobian_at(s, X, z):
        t = s.flat(); P = len(t); need = len(X); n = s.tokens*s.d; f = lambda t, z, x: s.f(s.unflat(t), z, x); y = lambda t, z: s.output(s.unflat(t), z); v = torch.func.vmap; jac = torch.func.jacrev
        fz, ft = v(jac(f, 1), (None, 0, 0))(t, z, X).reshape(need, n, n), v(jac(f, 0), (None, 0, 0))(t, z, X).reshape(need, n, P)
        dz = torch.linalg.solve(torch.eye(n) - fz, ft); s.stable = float(torch.linalg.eigvals(fz).abs().amax())
        return (v(jac(y, 0), (None, 0))(t, z).reshape(need, -1, P) + v(jac(y, 1), (None, 0))(t, z).reshape(need, -1, n) @ dz).reshape(-1, P)

    def unrolled(s, steps, seed=1, spread=1.5, points=None, damping=1.):
        """the same for the state after so many steps z -> f(z, x) from z = 0"""
        t = s.flat(); need = points or int(2*len(t)/(s.dout*s.tokens)) + 20; X = s.inputs(need, seed, spread)
        def out(t, x):
            P = s.unflat(t); z = torch.zeros(s.tokens, s.d)
            for _ in range(steps): z = (1 - damping)*z + damping*s.f(P, z, x)
            return s.output(P, z)
        return torch.func.vmap(torch.func.jacrev(out), (None, 0))(t, X).reshape(-1, len(t))

    def redundant(s):
        """the formulas of the paper"""
        d, S = s.d, len(s.cell); same = s.skip == 'identity'; att = [c for c in s.cell if 'attention' in c]; mlps = sum('mlp' in c for c in s.cell); relu = s.act == 'relu'
        if s.form in ('gru', 'two grus', 'lstm'): return d*(d + s.din + 1)*(s.form == 'gru')      # the update gate
        if s.form: return (d*d if s.form == 'monotone' else 0) + 2*d*relu                    # ReLU: a factor for every unit, and its own weight W_kk
        if s.skip == 'gate': return d*(d + 1) + d*(d + s.din + 1) if S == 1 else 2*d       # one sublayer: the gate, and what is free without a skip.  Two: a factor and an origin for every entry of the states
        out = 2*s.H*s.k**2*len(att) + s.m*relu*mlps                                     # inside the heads; one factor per ReLU unit
        if s.norm: return out + s.after_norm()
        out += d*d*(1 if same else S) + d*d*(s.skip is not None and S == 1)            # changes of basis; one sublayer with a skip: factors on the equation
        if s.biases: out += d*sum('attention' not in c and 'attention' not in s.cell[i - 1] for i, c in enumerate(s.cell)) if S > 1 else d*(not att)      # the origin of every state that a layer with a bias writes and MLP layers read
        if same: out += s.din*max(d - s.dout, 0)                                       # the state plus a linear function of the input
        return out

    def after_norm(s):
        d, S = s.d, len(s.cell); same = s.skip == 'identity'
        if s.norm == 'rms': return d*(d - 1)//2*(1 if same else S) + (S if not same else S == 1)
        return None


def singular_values(J):
    """of the Jacobian with columns of length one, relative to the largest.  A column below 1e-10 of the longest one is rounding and counts as zero"""
    n = J.norm(dim=0); full = n > 1e-10*n.max(); J = J*full/torch.where(full, n, 1.); J = torch.linalg.qr(J)[1] if J.shape[0] > J.shape[1] else J; s = torch.linalg.svdvals(J); return s/s[0]


def rank(sv, tol=1e-11): return int((sv > tol).sum())
