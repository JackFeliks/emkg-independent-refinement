"""Offline checks for the exact-real guard bridge. No package builds or fetches."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent.parent
COMPILER = '68218e876d2a38b1985b8590fff244a83c321783'
LOCK_SHA = '97f9030933d1d9e31c71bf945043f36426a86ee6ee8e450486b4121dba2134aa'
SOURCES = ['EMKG/Guard', 'proofs/Guard', 'proofs/PiInterval', 'proofs/PiGuard', 'proofs/PiReport']
THEOREMS = ['pi_enclosed', 'mesh_enclosed', 'seven_jump_formula', 'within_real',
            'above_real', 'report_tag', 'jump_real']
CONTROLS = [
    ('proofs/PiInterval', '3.14159265358979323846 : ℚ', '3.14159265358979323845 : ℚ',
     r'decide.*failed|proposition.*false|evaluated.*false|isFalse'),
    ('proofs/PiGuard', 'Real.sqrt (norm2 s.scalar) / h',
     'Real.sqrt (norm2 s.scalar true) / h', r'unsolved goals|type mismatch'),
    ('proofs/PiReport', 'r.guard = "above" ∧ B < J',
     'r.guard = "above" ∧ J < B', r'type mismatch|application type mismatch')
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def configure():
    exe = shutil.which(os.environ.get('EMKG_LEAN', 'lean'))
    require(exe is not None, 'Set EMKG_LEAN or add Lean to PATH')
    version = output(exe, '--version')
    require('version 4.31.0,' in version and COMPILER in version, 'Lean toolchain mismatch')
    print(version)
    packages = Path(os.environ['EMKG_LAKE_PACKAGES']).resolve(strict=True)
    lock = (HERE / 'lake-manifest.json').read_bytes()
    require(hashlib.sha256(lock).hexdigest() == LOCK_SHA, 'Lockfile mismatch')
    pins = json.loads(lock)['packages']
    require(len(pins) == 9, 'Expected nine dependencies')
    paths = []
    for pin in pins:
        p = packages / pin['name']
        repo = ['git', '--no-optional-locks', '-C', str(p)]
        require(output(*repo, 'rev-parse', 'HEAD') == pin['rev'], pin['name'] + ' revision')
        require(not output(*repo, 'status', '--porcelain'), pin['name'] + ' not clean')
        paths.append(str(p/'.lake/build/lib/lean'))
        print(pin['name'], pin['rev'], flush=True)
    return [exe, '--trust=0', '-DwarningAsError=true', '-j1'], paths


def main():
    command, paths = configure()
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        folder = Path(tmp)
        env = dict(os.environ, TMPDIR=tmp, LEAN_PATH=os.pathsep.join([tmp] + paths))
        def check(*args):
            p = subprocess.run([*command, *args], cwd=folder, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            return p.returncode, p.stdout.strip()
        for module in SOURCES:
            path = module + '.lean'
            src = (PROJECT/path).read_bytes()
            require(not re.search(rb'\b(sorry|sorryAx|admit|native_decide|axiom|unsafe)\b', src), path)
            (folder/path).parent.mkdir(exist_ok=True, parents=True)
            (folder/path).write_bytes(src)
            code, log = check('-o', module+'.olean', path)
            require(code == 0, log)
            print('PASS', path, hashlib.sha256(src).hexdigest(), flush=True)
        shutil.copyfile(HERE/'Axioms.lean', folder/'Axioms.lean')
        code, log = check('Axioms.lean')
        require(code == 0, log)
        print(log, flush=True)
        reports = re.findall(r"'EMKG\.Guard\.([^']+)' depends on axioms: \[([^\]]+)\]", log)
        require([name for name, _ in reports] == THEOREMS, 'Missing axiom report')
        for name, axs in reports:
            require(set(re.split(r',\s*', axs)) <= {'propext','Quot.sound','Classical.choice'}, name)
        for i, (module, good, bad, pattern) in enumerate(CONTROLS):
            raw = (folder/(module+'.lean')).read_text()
            require(raw.count(good) == 1, 'Mutation target drift in ' + module)
            path = f'Changed{i}.lean'
            (folder/path).write_text(raw.replace(good, bad))
            code, log = check(path)
            require(code != 0, 'Mutation accepted in ' + module)
            require(not re.search('timeout|unknown module|missing data|stack overflow|not found|'
                                  'unexpected token|unknown identifier|missing file|memory limit',
                                  log, re.I), log)
            require(re.search(pattern, log, re.I), log[:1600])
            print('REJECT', module, repr(bad), log.splitlines()[0], flush=True)
    print('PASS 5 fresh module builds, 7 axiom reports, 3 rejected changes')


if __name__ == '__main__':
    main()
