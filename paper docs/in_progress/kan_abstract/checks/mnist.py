"""A KAN trained on MNIST with the public code efficient-kan (Blealtan, efficient_kan/kan.py) and the settings of its example, and the exact removal of its redundant parameters.

Usage: python mnist.py <folder with kan.py> <folder with the four MNIST files> <file for the weights> [epochs]"""
import gzip, importlib.util, json, os, sys, time
import numpy as np, torch

code, data, weights = sys.argv[1:4]; epochs = int(sys.argv[4]) if len(sys.argv) > 4 else 10
spec = importlib.util.spec_from_file_location('efficient_kan', os.path.join(code, 'kan.py')); public = importlib.util.module_from_spec(spec); spec.loader.exec_module(public)


def images(name): return torch.tensor(np.frombuffer(gzip.open(os.path.join(data, name)).read(), np.uint8, offset=16).reshape(-1, 784).copy(), dtype=torch.float32)/255*2 - 1


def labels(name): return torch.tensor(np.frombuffer(gzip.open(os.path.join(data, name)).read(), np.uint8, offset=8).copy(), dtype=torch.long)


X, Y, x, y = images('train-images-idx3-ubyte.gz'), labels('train-labels-idx1-ubyte.gz'), images('t10k-images-idx3-ubyte.gz'), labels('t10k-labels-idx1-ubyte.gz')
torch.manual_seed(0); net = public.KAN([784, 64, 10])


def outputs(net, x): return torch.cat([net(b) for b in x.split(1000)])


if os.path.isfile(weights): net.load_state_dict(torch.load(weights, weights_only=True))
else:
    opt = torch.optim.AdamW(net.parameters(), lr=1e-3, weight_decay=1e-4); step = torch.optim.lr_scheduler.ExponentialLR(opt, gamma=.8)
    for e in range(epochs):
        t = time.time(); net.train()
        for at in torch.randperm(len(X)).split(64):
            opt.zero_grad(); torch.nn.functional.cross_entropy(net(X[at]), Y[at]).backward(); opt.step()
        step.step(); net.eval()
        with torch.no_grad(): print(f'epoch {e + 1}: {100*float((outputs(net, x).argmax(1) == y).double().mean()):.2f} % of the test images right, {time.time() - t:.0f} s', flush=True)
    torch.save(net.state_dict(), weights)


@torch.no_grad()
def reduce(net):
    """every redundant parameter gets a fixed value.  Returns the number of fixed entries"""
    fixed = 0
    for l in net.layers:                                                 # the scale of a spline goes into its coefficients
        l.spline_weight *= l.spline_scaler[..., None]; l.spline_scaler.fill_(1.); fixed += l.spline_scaler.numel()
    c = net.layers[0].spline_weight                                      # first layer, inputs in the grid: the first coefficient of all splines but one of a node becomes 0
    a = c[:, 1:, :1].clone(); c[:, 1:] -= a; c[:, 0] += a.sum(1); c[:, 1:, 0] = 0.; fixed += a.numel()
    l = net.layers[-1]                                                   # softmax: all functions into the last output become 0
    l.spline_weight -= l.spline_weight[-1:].clone(); l.base_weight -= l.base_weight[-1:].clone(); fixed += l.spline_weight[-1].numel() + l.base_weight[-1].numel()
    return fixed


import copy
size = sum(p.numel() for p in net.parameters()); out = {'parameters': size}
for kind, dtype in (('double', torch.float64), ('single', torch.float32)):
    a = copy.deepcopy(net).to(dtype); b = copy.deepcopy(a); fixed = reduce(b); z = x.to(dtype)
    with torch.no_grad():
        p, q = torch.log_softmax(outputs(a, z), 1), torch.log_softmax(outputs(b, z), 1); h = torch.cat([a.layers[0](s) for s in z.split(1000)])
        g = 2*torch.rand(2000, 784, dtype=dtype, generator=torch.Generator().manual_seed(1)) - 1; pr, qr = torch.log_softmax(outputs(a, g), 1), torch.log_softmax(outputs(b, g), 1)
    out[kind] = {'fixed': fixed, 'share': fixed/size, 'change': float((p - q).abs().max()/p.abs().max()), 'change on random images': float((pr - qr).abs().max()/pr.abs().max()), 'same digit': int((p.argmax(1) == q.argmax(1)).sum()), 'right before': int((p.argmax(1) == y).sum()), 'right after': int((q.argmax(1) == y).sum()),
                 'hidden values outside the grid': float((h.abs() > 1).double().mean()), 'hidden values up to': float(h.abs().max())}
print(json.dumps(out, indent=1))
