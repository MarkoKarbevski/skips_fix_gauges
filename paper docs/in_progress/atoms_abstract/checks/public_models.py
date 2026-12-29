"""Collects the counts for the public models from the outputs of the other scripts and sorts them by reason."""
import ast, re

REASON = {'first skip': 'A', 'first self-connection': 'A', 'last skip': 'B', 'last map and readout': 'B', 'last hidden state': 'B', 'two linear maps at the end': 'B', 'dependent coupling paths': 'C', 'weights without effect': 'D', 'readout weights that the choice of a head switches off': 'D',
    'embeddings for the radial networks': 'E', 'first messages, few elements': 'E', 'map in front of the first messages': 'F', 'basis of the first messages': 'F', 'hidden state between the layers': 'F', 'hidden scalars between the layers': 'F', 'hidden vectors between the layers': 'F', 'scalar features': 'F', 'shifts in front of the normalizations': 'F', 'scales': 'F'}
NAMES = {'A': 'matrices for every element, first layer', 'B': 'last hidden state', 'C': 'repeated products', 'D': 'outputs without effect', 'E': 'few elements, many features', 'F': 'free bases and scales'}
# name, elements, output file, start of its line, where the redundancy of the embedding of the elements belongs (E: more features than elements, F: a basis or scales), what was reduced: 'released' weights or 'random' ones, or only 'counted'
MODELS = [('MACE-MP, 256 channels', 89, 'mace_table', 'MACE_MPtrj_2022.9', '', 'released'), ('MACE-MP-0a small', 89, 'mace_table', '2023-12-10-mace-128-L0', '', 'released'), ('MACE-MP-0a medium', 89, 'mace_table', 'mace-mp-0-medium', '', 'released'), ('MACE-MP-0a large', 89, 'mace_table', '2024-01-07-mace-128-L2', '', 'released'),
    ('MACE-MP-0b small', 89, 'mace_table', 'mace_agnesi_small', '', 'released'), ('MACE-MP-0b medium', 89, 'mace_table', 'mace_agnesi_medium', '', 'released'), ('MACE-MP-0b2 large', 89, 'mace_table', 'mace-large-density-agnesi-stress', '', 'released'), ('MACE-MP-0b3 medium', 89, 'mace_table', 'mace-mp-0b3-medium', '', 'released'),
    ('MACE-MPA-0 medium', 89, 'mace_table', 'mace-mpa-0-medium', '', 'released'), ('MACE-OMAT-0 medium', 89, 'mace_table', 'mace-omat-0-medium', '', 'released'), ('MACE-OMAT-0 small', 89, 'mace_table', 'mace-omat-0-small', '', 'released'), ('MACE-OFF23 small', 10, 'mace_table', 'MACE-OFF23_small', '', 'released'), ('MACE-OFF23 medium', 10, 'mace_table', 'MACE-OFF23_medium', '', 'released'), ('MACE-OFF23 large', 10, 'mace_table', 'MACE-OFF23_large', '', 'released'),
    ('MACE-MH-1', 89, 'mace_nonlinear', 'MACE-MH-1', 'E', 'released'), ('MACE paper, acetylacetone', 3, 'mace_table', 'network of the MACE paper', '', 'random'),
    ('NequIP paper, aspirin', 3, 'nequip_paper_count', 'MD-17, aspirin', '', 'random'), ('NequIP paper, formate on copper', 4, 'nequip_paper_count', 'formate on copper', '', 'random'), ('NequIP paper, LiPS', 3, 'nequip_paper_count', 'LiPS', '', 'random'), ('NequIP paper, water', 2, 'nequip_paper_count', 'water', '', 'random'),
    ('GNoME', 94, 'gnome_count', '94 elements', '', 'random'), ('NequIP tutorial', 4, 'nequip_table', 'tutorial', 'E', 'random'), ('NequIP-OAM-S', 89, 'nequip_table', 'size S', 'F', 'random'), ('NequIP-OAM-M', 89, 'nequip_table', 'size M:', 'F', 'random'), ('NequIP-OAM-L', 89, 'nequip_table', 'size L:', 'F', 'random'), ('NequIP-OAM-XL', 89, 'nequip_table', 'size XL', 'F', 'counted'),
    ('SevenNet-0', 89, 'sevennet_table', 'SevenNet-0:', 'E', 'released'), ('Allegro tutorial', 3, 'allegro_count', 'tutorial', 'E', 'random'), ('Allegro-OAM-S', 89, 'allegro_count', 'Allegro-OAM-S', 'F', 'random'), ('Allegro-OAM-M', 89, 'allegro_count', 'Allegro-OAM-M', 'F', 'random'), ('Allegro-OAM-L', 89, 'allegro_count', 'Allegro-OAM-L', 'F', 'random')]


def collect(folder='output'):
    """name, elements, parameters, redundant parameters by reason, status"""
    out = []
    for name, Z, file, start, embedding, status in MODELS:
        line = next(l for l in open(f'{folder}/{file}.txt') if l.startswith(start)); N = int(re.search(r'([\d,]+) parameters', line)[1].replace(',', '')); d = {k: int(str(v).replace(',', '')) for k, v in ast.literal_eval(line[line.index('{'):]).items()}; r = dict.fromkeys('ABCDEF', 0)
        for k, v in d.items(): r[embedding if k == 'embedding of the elements' else REASON[k]] += v
        assert sum(r.values()) == int(re.search(r'([\d,]+) redundant', line)[1].replace(',', '')); out.append((name, Z, N, r, status))
    return out


if __name__ == '__main__':
    print('reasons:', NAMES)
    for name, Z, N, r, status in sorted(collect(), key=lambda x: -sum(x[3].values())/x[2]): k = sum(r.values()); print(f'{name:32s} {Z:3d} elements {N:11,d} parameters {k:11,d} redundant {100*k/N:5.1f} % {N - k:11,d} left  ' + '  '.join(f'{a} {100*v/N:4.1f}' for a, v in r.items()) + f'  {status}')
