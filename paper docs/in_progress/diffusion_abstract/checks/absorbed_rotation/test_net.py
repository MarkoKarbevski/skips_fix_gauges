"""our forward pass against the one of diffusers, on a small image"""
import torch, time
from common import *
from net import *
m = transformer(); tab = modulation_rows(m); print({k: tuple(v.shape) for k, v in tab.items()})
g = torch.Generator().manual_seed(0); H = 8; lat = torch.randn(H * H, 64, generator=g); ctx = 3 * torch.randn(12, D, generator=g)
n = Net(); v = Diag(tab); r = rope(12, H, H)
for j in (0, 5):
    t0 = time.time()
    with torch.no_grad():
        a = m(hidden_states=lat[None].to(B16), encoder_hidden_states=ctx[None].to(B16), timestep=torch.tensor([SIGMA[j]]), img_shapes=[[(1, H, H)]], img_mask=torch.tensor([[False] * 12 + [True] * (H * H // 4)]), return_dict=False)[0][0].float()
    t1 = time.time(); it = dict(var=v, txt=n.text(ctx), lat=lat, rope=(r[:12], r[12:])); b = n.step([it], j, True)[0]
    print(j, "relative difference", float((a[-H * H:] - b).norm() / b.norm()), "norm", float(b.pow(2).mean().sqrt()), f"{t1 - t0:.0f} s, {time.time() - t1:.0f} s", flush=True)
