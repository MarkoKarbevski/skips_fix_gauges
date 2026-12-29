"""What training did to the first skip of the released MACE-MP-0a models: the part that the network sees (one row for every element) and the part that it cannot see.

usage: python untouched.py <folder with the model files>"""
from mace_released import *

if __name__ == '__main__':
    for name in ('MACE-MP-0a small', 'MACE-MP-0a medium', 'MACE-MP-0a large'):
        folder, design, density, L, more = MODELS[name]; m, (Z, c, q, L) = rebuild(glob.glob(os.path.join(sys.argv[1], folder, '*.model'))[0], design, density, L, more)
        with torch.no_grad():
            E, S = m.node_embedding.linear.weight.view(Z, c), m.interactions[0].skip_tp.weight.view(c, Z, c); u = E/E.norm(dim=1, keepdim=True); seen = torch.einsum('zi,izj->zj', u, S); H = torch.linalg.qr(torch.cat([u.unsqueeze(2), torch.eye(c).expand(Z, c, c)], 2))[0][:, :, 1:c]      # an orthonormal basis of the directions that e(z) does not see
            unseen = torch.einsum('zij,izk->zjk', H, S); assert abs(float(seen.norm()**2 + unseen.norm()**2 - S.norm()**2)) < 1e-6*float(S.norm()**2)
        for part, x in (('seen', seen.flatten()), ('unseen', unseen.flatten())):
            x = x.numpy(); k = np.histogram(x, np.linspace(-6, 6, 61))[0]; print(f'{name}: {part}, {x.size} numbers, mean {x.mean():.4f}, standard deviation {x.std():.4f}, kurtosis {np.mean((x - x.mean())**4)/x.var()**2:.3f}, outside -6 to 6: {x.size - k.sum()}, histogram from -6 to 6 in steps of 0.2:', *k)
