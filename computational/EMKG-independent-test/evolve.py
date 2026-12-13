"""Run the actual implicit midpoint equation on the invariant magnetic sector.
All intermediate states go in a separate scratch directory. No reference is used.
"""
from experiment import BASE, start, simulate, write
import argparse
import numpy as np
from pathlib import Path

SPACE=[(L,128) for L in (32,64,128,256,512)]
TIME=[(8192,N) for N in (1,2,4,8,16)]
JOINT=[(32*N,N) for N in (1,2,4,8,16,32,64)]
FIXED=[(256,N) for N in (1,2,4,8,16,32,64,128)]
AUX=[(512,4),(1024,4),(2048,4),(4096,4),(2048,8),(2048,16),(2048,32),(2048,64)]
PATHS=[(32*n*n,n) for n in (1,2,4,8,16)]+[(32*n,n*n) for n in (1,2,4,8)]
PATHS+=[(128*n*n,n) for n in (1,2,4,8)]+[(512*n*n,n) for n in (1,2,4)]
CASES=list(dict.fromkeys(SPACE+TIME+JOINT+FIXED+AUX+PATHS))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('exe')
    parser.add_argument('cache',type=Path)
    parser.add_argument('--resume',action='store_true',help='Only for an unchanged executable and inputs')
    options=parser.parse_args()
    cache=options.cache
    cache.mkdir(parents=True,exist_ok=True)
    for L,N in CASES:
        path=cache/f'L{L}_N{N}'
        if options.resume and path.with_suffix('.csv').is_file(): continue
        rhs,y,log=simulate(options.exe,start(L),N)
        np.save(path.with_suffix('.npy'),y)
        np.save(cache/f'rhs{L}.npy',rhs)
        write(path.with_suffix('.csv'),log)
        print(f'PASS L={L} N={N} max residual {max(float(s["residual"]) for s in log):.3g}',flush=True)
if __name__=='__main__':
    main()
