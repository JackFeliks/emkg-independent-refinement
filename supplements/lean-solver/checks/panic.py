"""Inject an out-of-bounds band read in a disposable copy and require failure."""
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
with TemporaryDirectory() as tmp:
    copy = Path(tmp) / 'trial'
    copy.mkdir()
    for name in ('build.sh', 'compile.sh', 'lean-toolchain', 'Main.lean'):
        shutil.copyfile(ROOT / name, copy / name)
    shutil.copytree(ROOT / 'EMKG', copy / 'EMKG', ignore=shutil.ignore_patterns('*.olean', '*.c', '*.o'))
    target = copy / 'EMKG/Band.lean'
    text = target.read_text()
    old = '  if h : i < a.usize then a.uget i (bound h)'
    if text.count(old) != 1:
        raise RuntimeError('Unexpected band read definition')
    target.write_text(text.replace(old, '  let i := max i a.usize\n' + old))
    subprocess.run(['sh', 'build.sh'], cwd=copy, check=True, timeout=600)
    result = subprocess.run([copy / 'build/emkg-run', 'stop', '8', '32', '--out', 'result.npy'],
                            cwd=copy, capture_output=True, text=True, timeout=60)
    if (result.returncode == 0 or 'band read index' not in result.stderr or result.stdout.strip()
            or (copy / 'result.npy').exists()):
        raise RuntimeError((result.returncode, result.stdout[:100], result.stderr[:200]))
    print('PASS injected band read failed with nonzero exit and no result')
