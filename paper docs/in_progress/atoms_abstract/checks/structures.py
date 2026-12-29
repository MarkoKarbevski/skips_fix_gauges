"""Crystals and molecules for the comparisons of released models before and after the reduction."""
from ase.build import bulk, molecule
from ase.spacegroup import crystal


def crystals():
    cub = lambda s, p, a: crystal(s, p, spacegroup=221, cellpar=[a]*3 + [90]*3)
    return {'Si': bulk('Si', cubic=True), 'Cu': bulk('Cu', cubic=True)*(2, 2, 2), 'W': bulk('W', cubic=True)*(2, 2, 2), 'NaCl': bulk('NaCl', 'rocksalt', a=5.64, cubic=True), 'MgO': bulk('MgO', 'rocksalt', a=4.21, cubic=True), 'GaAs': bulk('GaAs', 'zincblende', a=5.65, cubic=True),
        'CsPbI3': cub(['Cs', 'Pb', 'I'], [(0, 0, 0), (.5, .5, .5), (.5, .5, 0)], 6.29), 'SrTiO3': cub(['Sr', 'Ti', 'O'], [(0, 0, 0), (.5, .5, .5), (.5, .5, 0)], 3.905)*(2, 2, 2),
        'TiO2 rutile': crystal(['Ti', 'O'], [(0, 0, 0), (.305, .305, 0)], spacegroup=136, cellpar=[4.594, 4.594, 2.959, 90, 90, 90])*(2, 2, 2), 'Fe2O3': crystal(['Fe', 'O'], [(0, 0, .3553), (.3059, 0, .25)], spacegroup=167, cellpar=[5.036, 5.036, 13.747, 90, 90, 120]),
        'LiFePO4': crystal(['Li', 'Fe', 'P', 'O', 'O', 'O'], [(0, 0, 0), (.2822, .25, .9747), (.0948, .25, .4182), (.0967, .25, .7428), (.4571, .25, .2060), (.1656, .0465, .2848)], spacegroup=62, cellpar=[10.332, 6.010, 4.692, 90, 90, 90])}


def molecules(): return {n: molecule(n) for n in ('H2O', 'CH3CH2OH', 'C6H6', 'CH3CONH2', 'CH3COOH', 'C5H5N', 'CH3SCH3', 'CH3CH2Cl', 'PH3', 'CF4', 'C2H6SO')if n in __import__('ase.collections', fromlist=['g2']).g2.names}
