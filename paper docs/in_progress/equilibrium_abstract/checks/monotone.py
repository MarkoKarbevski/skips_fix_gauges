"""The released monotone equilibrium network of Winston and Kolter (2020) for MNIST, and the exact removal of its redundant parameters.
z = ReLU(zW + xV + b) with W = -A'A + B - B' (their m = 1), and ten outputs in front of a softmax.

Usage: python monotone.py <mnist_fc_model_trained.pt of github.com/locuslab/monotone_op_net> <folder with the four MNIST files>"""
import collections, gzip, io, os, pickle, sys
import numpy as np, torch

weights, data = sys.argv[1:3]
images = lambda name: (torch.tensor(np.frombuffer(gzip.open(os.path.join(data, name)).read(), np.uint8, offset=16).reshape(-1, 784).copy(), dtype=torch.float64)/255 - .1307)/.3081
labels = lambda name: torch.tensor(np.frombuffer(gzip.open(os.path.join(data, name)).read(), np.uint8, offset=8).copy(), dtype=torch.long)
x, digit = images('t10k-images-idx3-ubyte.gz'), labels('t10k-labels-idx1-ubyte.gz')


class Numbers(pickle.Unpickler):
    """reads the old PyTorch format as plain numbers: everything but tensors of 32-bit numbers in a dictionary is refused"""
    def find_class(s, module, name):
        known = {('collections', 'OrderedDict'): collections.OrderedDict, ('torch', 'FloatStorage'): 'float', ('torch._utils', '_rebuild_tensor_v2'): lambda key, offset, shape, stride, *rest: (key, offset, shape, stride)}
        return known[module, name]

    def persistent_load(s, ident): return ident[2]


def read(path):
    f = open(path, 'rb')
    for _ in range(3): Numbers(f).load()
    table = Numbers(f).load(); store = {}
    for key in Numbers(f).load(): n = int.from_bytes(f.read(8), 'little'); store[key] = np.frombuffer(f.read(4*n), '<f4')
    return {k: torch.tensor(np.lib.stride_tricks.as_strided(store[key][offset:], shape, [4*q for q in stride]).copy()) for k, (key, offset, shape, stride) in table.items()}


s = read(weights); size = sum(v.numel() for v in s.values()); g = {k.split('.')[-2] + '.' + k.split('.')[-1]: v.double() for k, v in s.items()}
A, B, V, b, D, e = g['A.weight'], g['B.weight'], g['U.weight'].T, g['U.bias'], g['Wout.weight'].T, g['Wout.bias']; n = len(b)
triangle = lambda k: torch.triu(torch.ones(n, n, dtype=torch.bool), k)


def matrix(A, B): return (-A.T @ A + B - B.T).T              # row vectors: z goes to zW


def solve(W, r, z=None, tol=1e-13):
    """the state for every row of r = xV + b: Newton's method on the active units, from the Peaceman-Rachford iteration of the paper or from a given start"""
    I = torch.eye(n, dtype=W.dtype)
    if z is None:
        R = torch.linalg.inv(2*I - W); z = u = torch.zeros_like(r)
        for _ in range(300): h = 2*z - u; w = (h + r) @ R; u = 2*w - h; z = torch.relu(u)
    for _ in range(20):
        on = (z @ W + r > 0).to(W.dtype); M = I - W*on[:, None, :]; z = torch.linalg.solve(M.transpose(1, 2), (r*on)[..., None])[..., 0]
        if float((torch.relu(z @ W + r) - z).abs().max()) < tol*max(1., float(z.abs().max())): break
    return z, float((torch.relu(z @ W + r) - z).abs().max())


def outputs(W, V, b, D, e, x, start=None):
    z, rest = zip(*(solve(W, y @ V + b, None if start is None else start[1000*i:1000*(i + 1)]) for i, y in enumerate(x.split(1000)))); z = torch.cat(z); return torch.log_softmax(z @ D + e, 1), max(rest), z


fixed = 0
A1 = torch.linalg.qr(A)[1]; fixed += int((~triangle(0)).sum()); A1[~triangle(0)] = 0.            # A'A stays the same: A becomes upper triangular
B1 = torch.triu(B - B.T, 1); fixed += int((~triangle(1)).sum())                                   # B - B' stays the same: B becomes strictly upper triangular
D1, e1 = D - D[:, -1:], e - e[-1]; fixed += n + 1                                                # softmax: the last output becomes 0
W, W1 = matrix(A, B), matrix(A1, B1)
print(f'{size:,} parameters. A and B become triangular and the last output 0: {fixed:,} entries fixed ({100*fixed/size:.2f} %). Largest change of W: {float((W - W1).abs().max()/W.abs().max()):.0e}')
# ReLU: I - W may be multiplied by positive numbers from both sides.  We store W itself, with zeros on its diagonal, and make every bias 1 or -1
right = 1/b.abs(); left = (1 - W1.diagonal())*right; W2 = torch.eye(n, dtype=W.dtype) - (torch.eye(n, dtype=W.dtype) - W1)*right/left[:, None]; W2.fill_diagonal_(0.); V2, b2, D2 = V*right, b.sign(), D1/left[:, None]
total = n*n + 2*n + n + 1; print(f'With the 2n factors of the ReLU units, W stored as {n*n - n:,} numbers: {total:,} entries fixed or left out ({100*total/size:.2f} %), {size - total:,} left')
p, rest, z = outputs(W, V, b, D, e, x); print(f'residual of the equilibrium {rest:.0e}; right before: {int((p.argmax(1) == digit).sum()):,} of {len(x):,}')
for name, net, start in (('triangular', (W1, V, b, D1, e1), None), ('all', (W2, V2, b2, D2, e1), z*left)):     # with the factors I - W is not monotone any more, but its equilibrium is still unique: it is that of the old network times the factors
    q, rest, w = outputs(*net, x, start); print(f'{name:10s}: residual {rest:.0e}, same digit {int((p.argmax(1) == q.argmax(1)).sum()):,}, right {int((q.argmax(1) == digit).sum()):,}, log-probabilities change by {float((p - q).abs().max()/p.abs().max()):.1e} of the largest one')
