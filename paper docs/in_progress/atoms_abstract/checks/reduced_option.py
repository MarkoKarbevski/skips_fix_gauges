"""The option of the public MACE code for products with independent weights (use_reduced_cg, off by default).  It needs the package cuequivariance.
Prints the number of weights for one element and one channel, for three, two and one factors, without and with the option."""
import warnings; warnings.filterwarnings('ignore')
import torch
torch.serialization.add_safe_globals([slice])            # e3nn's own table of constants, inside the installed package
torch.set_default_dtype(torch.float64)
import cuequivariance
from e3nn import o3
from mace.modules.symmetric_contraction import Contraction

if __name__ == '__main__':
    print('cuequivariance', cuequivariance.__version__)
    for reduced in (False, True):
        for l, out in enumerate(('1x0e', '1x1o', '1x2e')):
            c = Contraction(o3.Irreps('1x0e+1x1o+1x2e+1x3o'), o3.Irreps(out), 3, use_reduced_cg=reduced, num_elements=1); sizes = [c.weights_max.shape[1]] + [w.shape[1] for w in c.weights]
            print(f'use_reduced_cg {str(reduced):5s} degree {l}: {" + ".join(map(str, sizes))} = {sum(sizes)} weights')
