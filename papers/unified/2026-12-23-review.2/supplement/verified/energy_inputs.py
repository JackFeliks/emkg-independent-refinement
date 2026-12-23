#!/usr/bin/env python3
"""Materialize the eight standard binary inputs for the optional energy tools."""
import argparse
from pathlib import Path
from dataset import DATA, FLOAT, L, binary, check, digest, radii, read_json, state


def prepare(folder):
    folder.mkdir(exist_ok=True, parents=True)
    for n in range(1,5):
        old,u,m,_ = radii(n)
        x,y = state(n-1),state(n)
        mid = b''.join(FLOAT.pack(*((r+s)*0.5 for r,s in zip(v,w)))
                       for v,w in zip(FLOAT.iter_unpack(x),FLOAT.iter_unpack(y),strict=True))
        check(digest(mid) == read_json('centres')[n]['mid'],'midpoint digest')
        for label,centre,widths in [('S',y,u),('M',mid,m)]:
            rad = FLOAT.pack(*map(binary,widths))*L
            check(len(rad) == len(centre), 'radius size')
            path = folder / f'{label}{n}.bin'
            with path.open('xb') as f:
                f.write(centre)
                f.write(rad)
            print(path.name,digest(centre),digest(rad))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    prepare(parser.parse_args().folder)
