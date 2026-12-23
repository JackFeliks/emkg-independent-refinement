"""Extract the pinned Newton loop unchanged except for its iteration cap."""
import hashlib
from pathlib import Path
import subprocess as sp
import sys, os

root=Path(__file__).resolve().parent
os.chdir(root)
src=Path('../EMKG-independent-test')
build=Path('build')
build.mkdir(exist_ok=True)
manifest={name:h for h,name in (r.split(maxsplit=1) for r in (src/'SHA256SUMS').read_text().splitlines())}
for name in ('solver.cpp','lattice.hpp','jets.hpp','bandsolve.hpp'):
    if hashlib.sha256((src/name).read_bytes()).hexdigest()!=manifest[name]:
        raise RuntimeError(name)
s=(src/'solver.cpp').read_text()
if hashlib.sha256(s.encode()).hexdigest()!='07dd1fe15801d69193cd062bcb6b60eeb6a33251f3b1c3c9456ca50506cd275d':
    # Pin the complete source before extracting between literal markers.
    raise ValueError('solver changed')
p=s[s.index('        EMKGBandLU lu;'):s.index('        if(!ok)')]
p=p[:p.index('                for(size_t j=0;j<x.size();j++)x[j]+=')] + '''
                for(size_t j=0;j<x.size();j++) y[j]=x[j]+step[j];
                return 0;
''' + p[p.index('            }\n            if(refactor ||'):]
p=p.replace('        bool ok=false;','').replace('iter<=18','iter<=cap')
p=p.replace('            if(res<=target', '''            stats[0]=iter; stats[1]=nLU; stats[2]=res; stats[3]=target;
            stats[4]=delta; stats[5]=H/L;
            if(res<=target''').replace('            if(refactor ||','            if(iter==cap) return 1;\n            if(refactor ||')
(build/'newton.inc').write_text(p)
flags=[os.getenv('CXX','clang++'),'-O3','-Wall','-Wextra','-Werror','-std=c++17','-ffp-contract=off','-I'+str(src)]
libs=['-framework','Accelerate'] if sys.platform=='darwin' else ['-llapack','-lblas']
sp.run(flags+[str(src/'solver.cpp'),*libs,'-o','build/solver'],check=True)
sp.run(flags+['-fPIC','-shared','bridge.cpp',*libs,'-o','build/bridge.so'],check=True)
# Reuse the same expression, exact derivative rules and periodic scatter with I.
jets=(src/'jets.hpp').read_text().replace('double','I')
jets=jets.replace('std::sqrt','isqrt').replace('std::cos','icos').replace('std::sin','isin').replace('||!k)','||k.zero())')
lattice=(src/'lattice.hpp').read_text().replace('"jets.hpp"','"interval_jets.hpp"')
lattice=lattice.replace('double','I').replace('2*std::acos(-1.)/L','tauInterval/I(L)')
if 'std::acos' in lattice or 'tauInterval/I(L)' not in lattice:raise RuntimeError('mesh definition')
(build/'interval_jets.hpp').write_text(jets)
(build/'interval_lattice.hpp').write_text(lattice)
sp.run(flags+['-fno-fast-math','-ffp-contract=off','-fPIC','-shared','spatial.cpp','-o','build/interval.so'],check=True)
sp.run(flags+['-fno-fast-math','-ffp-contract=off','-fPIC','-shared','probe.cpp','-o','build/probe.so'],check=True)
sp.run(flags+['-fno-fast-math','-ffp-contract=off','-fPIC','-shared','isolate.cpp','-o','build/isolate.so'],check=True)
