"""Offline fresh elaboration of midpoint tubes, with an executable-predicate mutation."""
import hashlib
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent.parent
PIN = runpy.run_path(str(HERE.parent / 'realpi/check.py'))
require = PIN['require']
MODULES = ['EMKG/Field', 'EMKG/Enclose', 'proofs/Propagate', 'proofs/Tube', 'proofs/TubeBridge']
REPORTS = [
    'Propagate.step', 'Propagate.chain', 'Propagate.Controls.threshold', 'Propagate.Controls.budget',
    'Weighted.variation_of_directional', 'Weighted.image_bound', 'Weighted.step', 'Weighted.chain',
    'Weighted.Controls.boundary', 'Enclose.Tube.passed', 'Enclose.Tube.real_bounds',
    'Enclose.Tube.certificate',
]


def main():
    command, paths = PIN['configure']()
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        folder = Path(tmp)
        env = dict(os.environ, TMPDIR=tmp, LEAN_PATH=os.pathsep.join([tmp] + paths))

        def build(name, good=True):
            path = name + '.lean'
            result = subprocess.run([*command, '-o', name + '.olean', path], cwd=folder, env=env,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = result.stdout.strip()
            require((result.returncode == 0) == good, log or 'unexpected compiler status')
            return log

        for name in MODULES + ['checks/propagate/Sharpness']:
            path = name + '.lean'
            source = (PROJECT / path).read_bytes()
            require(not re.search(rb'\b(sorry|sorryAx|admit|native_decide|axiom|unsafe)\b', source), path)
            (folder/path).parent.mkdir(exist_ok=True, parents=True)
            (folder/path).write_bytes(source)
            log = build(name)
            print('PASS', path, hashlib.sha256(source).hexdigest(), flush=True)
        print(log, flush=True)
        rows = re.findall(r"'EMKG\.([^']+)' depends on axioms:\s*\[([^\]]+)\]", log)
        require([name for name, _ in rows] == REPORTS, 'Missing axiom report')
        for name, axioms in rows:
            require(set(re.split(r',\s*', axioms)) <= {'propext', 'Quot.sound', 'Classical.choice'}, name)

        enclosure = folder / 'EMKG/Enclose.lean'
        old = 'a.image[i]! < a.radii[i]!'
        new = 'a.image[i]! ≤ a.radii[i]!'
        text = enclosure.read_text()
        require(text.count(old) == 1, 'Predicate mutation target drift')
        enclosure.write_text(text.replace(old, new))
        build('EMKG/Enclose')
        print('CONTROL compiled weakened Tube.passes predicate', flush=True)
        log = build('proofs/TubeBridge', good=False)
        require(not re.search('timeout|unknown module|missing data|stack overflow|not found|'
                              'unexpected token|unknown identifier|missing file|memory limit',
                              log, re.I), log)
        require('type mismatch' in log.lower() and 'u.image[i]! ≤ u.radii[i]!' in log and
                'u.image[i]! < u.radii[i]!' in log, log)
        print('REJECT', log, flush=True)
    print('PASS 6 module builds, 12 axiom reports, 3 proved counterexamples, 1 rejected weakening')


if __name__ == '__main__':
    main()
