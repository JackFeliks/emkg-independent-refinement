"""Replay in a fresh directory, preserving the reference records."""
from pathlib import Path
import tempfile, hashlib, shutil, subprocess as sp, sys, os, argparse

ROOT = Path(__file__).resolve().parent
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def verify(root):
    names = set()
    for line in (root / 'SHA256SUMS').read_text().splitlines():
        h, name = line.split('  ', 1)
        p = root / name
        if p.is_symlink() or p.resolve().parent == root.parent or ROOT not in p.resolve().parents:
            raise ValueError(name)
        if name in names or sha(p) != h:
            raise ValueError(name)
        names.add(name)
    print('PASS', len(names), 'listed files', flush=True)
    return names

def command(*args, folder=None, output=None):
    f = (folder/output).open('wb') if output else None
    try:
        print('+', *args, flush=True)
        sp.run(args, cwd=folder, check=True, stdout=f)
    finally:
        if f:
            f.close()

def proof(work):
    d = work/'lean-additions'
    a = Path(os.environ['EMKG_A_BUILD']).resolve()
    lean = Path(os.environ['EMKG_LEAN']).resolve()
    os.environ['PATH'] = str(lean.parent) + os.pathsep + os.environ['PATH']
    os.environ['EMKG_LEAN'] = str(lean)
    libs = Path(os.environ['EMKG_LAKE_PACKAGES']).resolve()
    records = (work/'solver/evidence/isolation-inputs.txt').read_text().splitlines()
    modules = (d/'modules').read_text().splitlines()
    if len(set(modules)) != 1244 or len(records) != 1244 or len(modules) != 1244:
        raise ValueError('replay size')
    for line, name in zip(sorted(records), modules):
        n, h, _ = line.split()
        candidates = [b/(n+'.lean') for b in (d, a/'new', a/'base')]
        found = [f for f in candidates if f.is_file()]
        if n != name or len(found) != 1 or sha(found[0]) != h:
            raise ValueError(n)
    print('PASS 1244 source records. Compiled dependencies must come from the trusted A build.', flush=True)
    os.environ['LEAN_PATH'] = os.pathsep.join(map(str, [d, a/'new', a/'base', *sorted(libs.glob('*/.lake/build/lib/lean'))]))
    command(lean, '--version', folder=d)
    flags = ['--trust=0','-DwarningAsError=true','-j2']
    for n in (d/'order').read_text().splitlines():
        command(lean, *flags, '-o', n+'.olean', n+'.lean', folder=d)
    command(lean, *flags, '--run', 'Kernel.lean', 'modules', folder=d)
    (d/'evidence').mkdir()
    (d/'build').mkdir()
    command(sys.executable, '-B', 'check_lean.py', folder=d)

def run(work, mode):
    d = work/'solver'
    original = ROOT/'solver/results'
    reference = work/'expected'
    reference.mkdir()
    def py(*args, output=None):
        command(sys.executable, '-B', *args, folder=d, output=output)
    def expect(*names):
        for name in names:
            shutil.copyfile(original/name, reference/name)
    def jobs(*stems):
        for s in stems:
            py(s+'.py')
    if mode == 'full':
        # Replacing the result directory here affects only the fresh copy.
        (d/'results').rename(work/'original-results')
        (d/'results').mkdir()
    (d/'build').mkdir()
    if mode in ('full', 'matrix'):
        command('bash', '../EMKG-independent-test/reproduce.sh', str(d/'build/base'), folder=d)
        py('../EMKG-independent-test/compare.py', str(d/'build/base'))
    jobs('build', 'homogeneous', 'branch_control', 'energy_control')
    expect('homogeneous.json', 'continuation.json')
    if mode in ('full', 'matrix'):
        jobs('benchmark', 'compare_work')
        expect('attempts.csv','runs.csv','steps.csv','matched_steps.csv')
    if mode == 'full':
        jobs('spatial','component','windows','isolate')
        py('certify.py','128','1','--limit','3','--out','results/validated128.npz',
           output='results/validated128.json')
    py('-m','unittest','-v','test_online','test_validation','test_product')
    if mode in ('small','full'):
        jobs('uniqueness')
        expect('uniqueness.json')
    if mode == 'full':
        jobs('largest', 'large_retry', 'field_boxes')
        py('resume.py', '7', '8', '21')
        py('resume.py', '6', '12', '20')
    if mode in ('large','full'):
        if mode == 'large':
            py('-c',"""import online as o
import numpy as np
from experiment import start,simulate
p=o.BASE/'base/states'
p.mkdir(parents=True)
np.save(p/'L8192_N8.npy',simulate(o.BASE/'solver',start(8192),8)[1])""")
        py('certify.py', '8192', '8', '--wide', '--progress', '--out', 'results/validated8192.npz',
           output='results/validated8192.json')
        jobs('verify_large')
        expect('validated8192.npz','validated8192.json')
    py('compare_replay.py',str(original if mode == 'full' else reference))

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=['verify','quick','small','large','matrix','full','proof'])
    mode = p.parse_args().mode
    names = verify(ROOT)
    if mode != 'verify':
        os.environ.update(PYTHON=sys.executable, PYTHONDONTWRITEBYTECODE='1', VECLIB_MAXIMUM_THREADS='1',
                          OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1')
        work = Path(tempfile.mkdtemp(prefix='emkg-replay-')).resolve()
        print('New work directory', work, flush=True)
        for name in sorted(names):
            # certify.py creates the NPZ exclusively. The archived pair belongs
            # to the reference set, never to the fresh large-run output paths.
            if mode == 'large' and name in ('solver/results/validated8192.npz',
                                             'solver/results/validated8192.json'):
                continue
            dest = work/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/name, dest)
        if mode == 'proof':
            proof(work)
        else:
            run(work, mode)
    print('PASS',mode)

