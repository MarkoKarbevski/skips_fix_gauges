"""A real forecast of the released model GraphCast_small with the public code of its authors, before and after the removal of its redundant parameters.

Input: the weather of 1 January 2022 (ERA5, 1 degree, 13 pressure levels) that comes with the code; forecast: 6 hours later.
  released    the parameters of the file
  random      the parameters that never act are replaced by random numbers
  reduced     all redundant parameters are fixed; computed in 64 bit by graphcast_released.py and rounded to the 32 bit of the code
usage: python graphcast_forecast.py <folder with the package weathernext> <folder with the package xarray_jax> <folder with small.npz, era5_1deg_13.nc and the three files of statistics> <folder with small_random.npz and small_reduced.npz>"""
import dataclasses, os, sys, time
sys.path[:0] = sys.argv[1:3]
import haiku as hk, jax, numpy as np, xarray, xarray_jax
from weathernext.utils import checkpoint, data_utils, normalization
from weathernext.weathernext1_graph import graphcast

data, made = sys.argv[3:5]; files = {'released': f'{data}/small.npz', 'random': f'{made}/small_random.npz', 'reduced': f'{made}/small_reduced.npz'}


def load(path):
    with open(path, 'rb') as f: return checkpoint.load(f, graphcast.CheckPoint)


c = load(files['released']); stats = {k: xarray.load_dataset(f'{data}/{k}.nc') for k in ('diffs_stddev_by_level', 'mean_by_level', 'stddev_by_level')}
inputs, targets, forcings = data_utils.extract_inputs_targets_forcings(xarray.load_dataset(f'{data}/era5_1deg_13.nc', decode_timedelta=True), target_lead_times=slice('6h', '6h'), **dataclasses.asdict(c.task_config))


@hk.transform_with_state
def forecast(inputs, template, forcings): return normalization.InputsAndResiduals(graphcast.GraphCast(c.model_config, c.task_config), **stats)(inputs, targets_template=template, forcings=forcings)


run = jax.jit(forecast.apply); out = {}
for name, path in files.items():
    t = time.time(); y = run(load(path).params, {}, jax.random.PRNGKey(0), inputs, targets*np.nan, forcings)[0]; out[name] = {k: np.asarray(xarray_jax.unwrap_data(v)).astype(np.float64) for k, v in y.items()}; print(f'{name}: {time.time() - t:.0f} s', flush=True)

area = np.cos(np.deg2rad(targets.lat.values)); area = area/area.mean(); rms = lambda e: float(np.sqrt((e**2*area[:, None]).mean()))
order = lambda ds, k: np.asarray(ds[k].transpose('batch', 'time', ..., 'lat', 'lon').values, dtype=np.float64)
print('\nroot mean square over the globe               error of the forecast | change of the weather in 6 hours | largest change of the forecast: random | reduced')
for k, unit in (('2m_temperature', 'K'), ('10m_u_component_of_wind', 'm/s'), ('mean_sea_level_pressure', 'Pa'), ('temperature', 'K'), ('geopotential', 'm2/s2'), ('specific_humidity', 'kg/kg')):
    y = out['released'][k]; w = order(targets, k); before = order(inputs, k)[:, -1:]; assert y.shape == w.shape, (y.shape, w.shape); print(f'   {k + " (" + unit + ")":40s} {rms(y - w):10.3g} | {rms(before - w):10.3g} | {np.abs(out["random"][k] - y).max():10.3g} | {np.abs(out["reduced"][k] - y).max():10.3g}')
same = all(np.array_equal(out['random'][k], out['released'][k]) for k in out['released']); print('random numbers in the parameters that never act: the forecast is', 'the same in every bit' if same else 'DIFFERENT')
spread = {k: np.abs(out['released'][k] - order(inputs, k)[:, -1:]) for k in out['released'] if k in inputs}; print('largest change by the reduction, divided by the largest step of the forecast from the input: %.0e' % max(np.abs(out['reduced'][k] - out['released'][k]).max()/spread[k].max() for k in spread))
