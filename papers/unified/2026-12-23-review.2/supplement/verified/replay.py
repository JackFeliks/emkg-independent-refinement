#!/usr/bin/env python3
"""Regenerate the scalar interval coefficients and recheck all exact row sums."""
import ctypes as ct
import math
import os
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path
from struct import Struct

from dataset import (D, FLOAT, L, ROOT, ROW, SCALE, W, binary, check, compact,
                     digest, radii, read_json, scaled, state)

RAW = Struct('<23d')
REAL = ct.c_double
INT = ct.c_int
POINTER = ct.POINTER(REAL)


def build(directory):
    check(sys.byteorder == 'little', 'little-endian host required')
    source = ROOT / 'rebuild' / 'stream.cpp'
    target = directory / 'rerun.so'
    subprocess.run(['g++', '-std=c++20', '-O3', '-march=native', '-ffp-contract=off',
                    '-fno-fast-math', '-fopenmp', '-fPIC', '-shared', '-fvisibility=hidden',
                    str(source), '-o', str(target)], check=True)
    lib = ct.CDLL(str(target))
    f = lib.stream_step
    f.argtypes = [INT, INT, POINTER, POINTER, REAL, REAL, REAL, REAL,
                  POINTER, POINTER, POINTER, INT, POINTER]
    f.restype = INT
    return f


def rerun(n, f):
    data = read_json(f'exact{n}')
    old, widths, _, _ = radii(n)
    previous = FLOAT.pack(*(binary(a) for a in old))*L
    values = REAL * (L*D)
    x = values.from_buffer_copy(state(n-1))
    y = values.from_buffer_copy(state(n))
    feed = values.from_buffer_copy(previous)
    w0 = binary(read_json('witness')[n-1]['guard'][4])
    weights = (REAL*D)(*([w0]*11 + [1]*11))
    out = (REAL*28)()
    block = (REAL * (L*D*(D+1)))()
    ku = float(Q(1,200))
    kl = math.nextafter(ku, 0)
    check(Q(kl) <= Q(1,200) <= Q(ku), 'time-step interval')
    status = f(L, 24, x, y, data['outer'], kl, ku, ku, weights, out, feed, 256, block)
    check(status == 0, f'interval code {status}')
    check(list(out) == data['vector'], f'step {n} output values differ')
    check([scaled(v) for v in out[6:]] == widths, 'output widths')
    fingerprint = digest(block)
    check(fingerprint == data['raw_sha256'], f'raw table digest differs: {fingerprint}')
    print(f'{n}   regenerated raw SHA-256 {fingerprint}', flush=True)
    return data, block, widths


def scan(n, data, block, widths):
    # For 2^512 C and 2^256 u in integer arithmetic all products have scale 2^768.
    factor = 1 << 512
    limit = [u*factor for u in widths]
    def numerator(x):
        a,b = x.as_integer_ratio()
        check(a >= 0 and b <= factor, 'coefficient range')
        return a << (513 - b.bit_length())
    maxima = [[0]*3 for _ in range(D)]
    indices = [[0]*3 for _ in range(D)]
    stored = compact(n, data['raw_sha256'])
    rows = zip(RAW.iter_unpack(block), ROW.iter_unpack(stored), strict=True)
    for index,(row, cells) in enumerate(rows):
        i,j = divmod(index,D)
        den = limit[j]
        terms = [numerator(v)*u for v,u in zip(row, widths+[W])]
        t = sum(terms[:-1])
        b = terms[-1]
        check(t+b < den, 'self-map inequality')
        for product,c in zip(terms,cells):
            check((c-1)*den < SCALE*product <= c*den, 'upward rounding')
        for k,val in enumerate((t,t+b,b)):
            if val > maxima[j][k]:
                maxima[j][k], indices[j][k] = val, i
    for j,row in enumerate(data['rows']):
        check(row['where'] == indices[j], 'maximizers')
        for key,value in zip(('t','total','rhs'),maxima[j]):
            check(row[key] << 768 == value << row['scale_bits'], 'exact maxima')
    print(f'{n}   {L*D:,} raw rows, {L*D*(D+1):,} upward roundings and all extrema agree', flush=True)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS','4')
    steps = list(map(int,sys.argv[1:])) or [1,2,3,4]
    check(all(1 <= n <= 4 for n in steps), 'step must be 1..4')
    with tempfile.TemporaryDirectory() as tmp:
        fn = build(Path(tmp))
        for number in steps:
            scan(number, *rerun(number, fn))
