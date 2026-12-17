"""Replay the complete local proof from Lean source with a fresh object directory."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parent
SOURCES = {'.'.join(p.with_suffix('').parts): p for parent in
           (Path('.'), Path('Astra'), Path('DiagonalRamseyImpl'))
           for p in parent.glob('*.lean')}
IMPORT = re.compile(r'^(?:(?:public|private|meta|all) )*import ([\w.]+)', re.M)
AXIOMS = '[propext, Classical.choice, Quot.sound]'


DIRECT = 'DiagonalRamseyImpl.Astra.Direct.'
REPORTS = {
    'Endpoint': [DIRECT + key for key in ('precisionRamsey','precisionColours','unequal',
                                         'allOrders','endpointRamsey')],
    'Growth': [DIRECT + key for key in ('leastForcing', 'growth')],
    'PushMixed': ['DiagonalRamseyImpl.Push.sharp_product'],
    'Optimal': ['DiagonalRamseyImpl.Push.Optimal.least'],
}


def compile_one(name, build, env):
    src = SOURCES[name]
    obj = build / src.with_suffix('.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    cmd = ['lean', '-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
           '-o', str(obj), str(src)]
    result = subprocess.run(cmd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise SystemExit(f'{name} failed\n{result.stdout}')
    return result.stdout


def run(build, jobs):
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(build), env.get('LEAN_PATH', '')])
    env['LEAN_NUM_THREADS'] = '1'
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    print(version, flush=True)
    if 'version 4.35.0,' not in version:
        raise SystemExit('Expected Lean 4.35.0')
    deps = {}
    for name, path in SOURCES.items():
        text = path.read_text()
        code = re.sub(r'/-.*?-/|--[^\n]*', '', text, flags=re.S)
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', code):
            raise SystemExit(f'Unexpected declaration or tactic in {path}')
        deps[name] = set(IMPORT.findall(code)) & SOURCES.keys()
    pending = set(deps)
    done, running = set(), {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = sorted(m for m in pending if deps[m] <= done)
            for name in ready[:jobs-len(running)]:
                pending.remove(name)
                running[pool.submit(compile_one, name, build, env)] = name
            if not running:
                raise SystemExit(f'Import cycle among {pending}')
            for task in wait(running, return_when=FIRST_COMPLETED).done:
                name = running.pop(task)
                output = task.result()
                done.add(name)
                print(f'{len(done)}/{len(deps)}  {name}', flush=True)
                for theorem in REPORTS.get(name, []):
                    expected = f"'{theorem}' depends on axioms: {AXIOMS}"
                    if expected not in output.splitlines():
                        raise SystemExit(f'Check axiom output for {theorem}\n{output}')
                    print(expected, flush=True)
    if not set(REPORTS) <= done:
        raise SystemExit('Missing proof modules')
    print('All modules passed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-j', type=int, default=2, help='parallel modules')
    args = parser.parse_args()
    if Path.cwd() != ROOT or args.j < 1:
        raise SystemExit('Run from the lean directory with a positive worker count.')
    with TemporaryDirectory(prefix='ramsey-') as directory:
        run(Path(directory), args.j)
