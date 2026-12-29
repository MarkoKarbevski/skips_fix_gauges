"""An equilibrium network with one MLP layer and an identity skip, trained on MNIST, and the exact removal of its redundant parameters.
z = z + tanh(zU + xV + b)W + c with d = 32 and 128 hidden units; ten outputs zD + e in front of a softmax.
The loss has a small penalty on the squared state, because a state that runs away means an input without an equilibrium.

Usage: python mnist.py <folder with the four MNIST files> <file for the weights> [epochs]"""
import gzip, json, os, sys, time
import numpy as np, torch
from reductions import reduce

data, weights = sys.argv[1:3]; epochs = int(sys.argv[3]) if len(sys.argv) > 3 else 10; torch.set_default_dtype(torch.float32); d, m, din, dout = 32, 128, 784, 10
images = lambda name: torch.tensor(np.frombuffer(gzip.open(os.path.join(data, name)).read(), np.uint8, offset=16).reshape(-1, 784).copy(), dtype=torch.float32)/255*2 - 1
labels = lambda name: torch.tensor(np.frombuffer(gzip.open(os.path.join(data, name)).read(), np.uint8, offset=8).copy(), dtype=torch.long)
X, Y, x, y = images('train-images-idx3-ubyte.gz'), labels('train-labels-idx1-ubyte.gz'), images('t10k-images-idx3-ubyte.gz'), labels('t10k-labels-idx1-ubyte.gz')


def update(P, z, u): return torch.tanh(z @ P['U'] + u) @ P['W'] + P['c']                 # what the layer adds to the state; u = xV + b


def newton(P, z, u):
    """the Jacobian of the update, for every row"""
    s = 1 - torch.tanh(z @ P['U'] + u)**2; return torch.einsum('dk,nk,ke->nde', P['U'], s, P['W'])


@torch.no_grad()
def equilibrium(P, u, steps=60, tol=1e-5):
    """Newton's method; a step is halved until the update gets smaller"""
    z = torch.zeros(len(u), d, dtype=u.dtype); g = update(P, z, u); size = g.norm(dim=1)
    for _ in range(steps):
        if float(size.max()) < tol: break
        step = torch.linalg.solve(newton(P, z, u).transpose(1, 2), g[..., None])[..., 0]; step = step/(step.norm(dim=1)/20).clamp(min=1)[:, None]; t = torch.ones(len(u), dtype=u.dtype); done = torch.zeros(len(u), dtype=torch.bool)
        for _ in range(12):
            w = z - t[:, None]*step; h = update(P, w, u); s = h.norm(dim=1); ok = ~done & (s < size); z = torch.where(ok[:, None], w, z); g = torch.where(ok[:, None], h, g); size = torch.where(ok, s, size); done |= ok
            if bool(done.all()): break
            t = torch.where(done, t, t/2)
        if not bool(done.any()): break                                                          # rounding
    return z, size


def logits(P, x):
    """with the derivative at the equilibrium: one Newton step whose Jacobian counts as a constant"""
    u = x @ P['V'] + P['b']; z, size = equilibrium(P, u.detach())
    if torch.is_grad_enabled(): z = z - torch.linalg.solve(newton(P, z, u).detach().transpose(1, 2), update(P, z, u)[..., None])[..., 0]
    return z @ P['D'] + P['e'], size, z


if __name__ == '__main__':
    g = torch.Generator().manual_seed(0); r = lambda *a: torch.randn(*a, generator=g)
    if os.path.isfile(weights): P = torch.load(weights, weights_only=True)
    else:
        P = dict(U=r(d, m)/d**.5, V=r(din, m)*.5/din**.5, b=torch.zeros(m), c=torch.zeros(d), D=r(d, dout)/d**.5, e=torch.zeros(dout)); P['W'] = -P['U'].T*2*(d/m) + .1*r(m, d)/m**.5
        for v in P.values(): v.requires_grad_(True)
        opt = torch.optim.Adam(P.values(), lr=1e-3); plan = torch.optim.lr_scheduler.CosineAnnealingLR(opt, epochs)
        for epoch in range(epochs):
            t, worst = time.time(), 0.
            for at in torch.randperm(len(X), generator=g).split(128):
                out, size, z = logits(P, X[at]); worst = max(worst, float(size.max())); loss = torch.nn.functional.cross_entropy(out, Y[at]) + 1e-3*z.square().sum(1).mean(); opt.zero_grad(); loss.backward(); torch.nn.utils.clip_grad_norm_(P.values(), 1.); opt.step()
            plan.step()
            with torch.no_grad(): out = [logits(P, b) for b in x.split(1000)]
            print(f'epoch {epoch + 1}: {100*float((torch.cat([o for o, _, _ in out]).argmax(1) == y).double().mean()):.2f} % of the test images right, largest rest of an equilibrium {max(float(s.max()) for _, s, _ in out):.0e} (training {worst:.0e}), {time.time() - t:.0f} s', flush=True)
        P = {k: v.detach() for k, v in P.items()}; torch.save(P, weights)
    size = sum(v.numel() for v in P.values()); out = {'parameters': size}
    for kind, dtype, tol in (('double', torch.float64, 1e-13), ('single', torch.float32, 1e-5)):
        old = {k: v.to(torch.float64) for k, v in P.items()}; new, F, state = reduce(old, 'identity', softmax=True); fixed = {k: int(v.sum()) for k, v in F.items()}; old, new = {k: v.to(dtype) for k, v in old.items()}, {k: v.to(dtype) for k, v in new.items()}; p, q, rest, other = [], [], 0., 0.
        for b in x.to(dtype).split(1000):
            z, s = equilibrium(old, b @ old['V'] + old['b'], 200, tol); w, s2 = equilibrium(new, b @ new['V'] + new['b'], 200, tol); rest = max(rest, float(s.max()), float(s2.max())); other = max(other, float((state(z.double(), b.double()).to(dtype) - w).abs().max()/w.abs().max())); p.append(z @ old['D'] + old['e']); q.append(w @ new['D'] + new['e'])
        p, q = torch.log_softmax(torch.cat(p), 1), torch.log_softmax(torch.cat(q), 1)
        out[kind] = {'fixed': sum(fixed.values()), 'fixed by matrix': fixed, 'share': sum(fixed.values())/size, 'largest rest of an equilibrium': rest, 'new equilibrium against the formula': other, 'change of the log-probabilities': float((p - q).abs().max()/p.abs().max()), 'same digit': int((p.argmax(1) == q.argmax(1)).sum()), 'right before': int((p.argmax(1) == y).sum()), 'right after': int((q.argmax(1) == y).sum())}
    print(json.dumps(out, indent=1))
