"""Lossless decoding of the archived lattice states. Python standard library only."""
import ast
import hashlib
import json
import lzma
import struct
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'data'
L, D, W, SCALE = 16384, 22, 1 << 256, 1 << 16
FLOAT = struct.Struct('<22d')
ROW = struct.Struct('<23H')


def check(test, why):
    if not test:
        raise ValueError(why)


def read_json(name):
    return json.loads((DATA / (name + '.json')).read_text(encoding='ascii'))


def digest(b):
    return hashlib.sha256(b).hexdigest()


def scaled(number):
    a, b = number.as_integer_ratio()
    z, r = divmod(W*a, b)
    check(r == 0, 'not a dyadic multiple of 2^-256')
    return z


def binary(z):
    x = float(Fraction(z, W))
    check(scaled(x) == z, 'not exactly representable in binary64')
    return x


def state(n):
    # Each 64-bit pattern was differenced four times down its field.
    # Byte planes are stored consecutively, least significant first.
    raw = lzma.decompress((DATA / f'state{n}.xz').read_bytes())
    check(len(raw) == D*L*8, 'state size')
    dest = bytearray(D*L*8)
    for j in range(D):
        temp = bytearray(L*8)
        for k in range(8):
            off = (8*j + k)*L
            temp[k::8] = raw[off:off+L]
        z = list(struct.unpack(f'<{L}Q', temp))
        for _ in range(4):
            for i in range(1, L):
                z[i] = (z[i]+z[i-1]) & ((1 << 64)-1)
        packed = struct.pack(f'<{L}Q', *z)
        for k in range(8):
            dest[j*8+k::D*8] = packed[k::8]
    hashes = read_json('centres')
    check(digest(dest) == hashes[n]['y' if n else 'x'], 'state digest')
    if n < 4:
        check(digest(dest) == hashes[n+1]['x'], 'next input digest')
    return bytes(dest)


def compact(n, expected_hash):
    def array(z, key, kind, shape):
        b = z.read(key+'.npy')
        check(b[:8] == b'\x93NUMPY\x01\x00', 'NPY version')
        end = 10 + int.from_bytes(b[8:10], 'little')
        head = ast.literal_eval(b[10:end].decode('ascii').strip())
        check(head == dict(descr=kind,fortran_order=False,shape=shape), 'NPY header')
        return b[end:]
    with ZipFile(DATA / f'compact{n}.npz') as z:
        got = array(z, 'source', '<U64', ()).decode('utf-32-le')
        check(got == expected_hash, 'table provenance label')
        data = array(z, 'a', '<u2', (L,D,D+1))
        check(len(data) == L*D*ROW.size, 'table size')
        return data


def radii(n):
    values = read_json('witness')[n-1]['fields']
    check([f[0] for f in values] == list(range(D)), 'field indices')
    return tuple([f[j] for f in values] for j in (1, 2, 3, 4))
