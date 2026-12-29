"""Table 3: the formulas at the sizes of the monotone equilibrium networks of Winston and Kolter (2020), from their public code and the table of sizes in their appendix.
W = (1 - m)I - A'A + B - B' with matrices A and B (one fully connected network) or convolutions with 3 x 3 kernels, ReLU, ten outputs in front of a softmax.
monotone_conv.py checks the formulas on small networks of the same form."""


def line(name, P, R, published): print(f'{name:58s} {P:9,d} parameters ({"as published" if P == published else f"published: {published:,}"}), {R:7,d} redundant, {100*R/P:5.2f} %')


def dense(n, x=784):
    """the turn of A and the symmetric part of B: n^2.  ReLU: a factor and its own weight for every unit.  Softmax: one row of the readout"""
    return 2*n*n + x*n + n + 10*n + 10, n*n + 2*n + n + 1


def one(n, x, size):
    """the state is a picture with n channels and a border of zeros; the readout is a matrix behind the mean over squares of 4 x 4"""
    f = n*((size + 2)//4)**2; return 9*x*n + n + 18*n*n + 2 + 10*f + 10, 5*n*n + 3 + f + 1


def several(c, x, size):
    """pictures of sizes s, s/2, s/4 with c channels, each with a border of zeros; the readout reads the coarsest one, whose border is always zero"""
    L = len(c); s = size//2**(L - 1); f = c[-1]*(s + 2)**2; border = c[-1]*((s + 2)**2 - s*s)
    return 9*x*c[0] + c[0] + 18*sum(a*a for a in c) + 9*sum(a*b for a, b in zip(c, c[1:])) + 3*L - 1 + 10*f + 10, 5*sum(a*a for a in c) + 3*L + 9*border + f + 1


line('MNIST, fully connected, 87 units', *dense(87), 84313)
line('CIFAR-10, one resolution, 81 channels', *one(81, 3, 32), 172218)
line('CIFAR-10, one resolution, 200 channels', *one(200, 3, 32), 853612)
line('CIFAR-10, three resolutions, (16, 32, 60) channels', *several((16, 32, 60), 3, 32), 170194)
line('CIFAR-10, three resolutions, (64, 128, 128) channels', *several((64, 128, 128), 3, 32), 1014546)
