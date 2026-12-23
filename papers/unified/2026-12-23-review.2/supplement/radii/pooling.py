"""An integer obstruction to coefficientwise pooling before upward rounding.

Run with Python 3.10+ and the standard
library. An optional argument specifies the path to supplement/verified.
"""
import argparse
import ast
import json
from pathlib import Path
from struct import Struct
from zipfile import ZipFile

L, D, W = 16384, 22, 65536
ROW = Struct("<23H")
# Zero-based field and exact numerator at the third iterate, denominator W**3.
CERTIFICATES = (
    (5, 288722348896544),
    (10, 284139496355911),
    (16, 292309597956853),
    (16, 294413811400740),
)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def payload(archive, key, dtype, shape):
    raw = archive.read(key + ".npy")
    check(raw[:8] == b"\x93NUMPY\x01\0", "NPY version")
    start = 10 + int.from_bytes(raw[8:10], "little")
    header = ast.literal_eval(raw[10:start].decode("ascii").strip())
    check(header == dict(descr=dtype, fortran_order=False, shape=shape), "NPY header")
    return raw[start:]


def load(verified, n):
    base = verified / "data"
    meta = json.loads((base / f"exact{n}.json").read_text(encoding="ascii"))
    check(meta["n"] == n and len(meta["rows"]) == D, "step or field count")
    with ZipFile(base / f"compact{n}.npz") as archive:
        label = payload(archive, "source", "<U64", ()).decode("utf-32-le")
        check(label == meta["raw_sha256"], "raw table label")
        table = payload(archive, "a", "<u2", (L, D, D + 1))
    check(len(table) == L * D * ROW.size, "compact row count")
    return table, meta


def lower_rows(table, meta):
    rows = []
    for j, field in enumerate(meta["rows"]):
        sites = field["where"][:2]
        check(field["j"] == j and len(sites) == 2, "field or site count")
        check(all(type(i) is int and 0 <= i < L for i in sites), "site index")
        # No extremality assumption on the sites. The last column is affine.
        pair = [ROW.unpack_from(table, ROW.size * (D * i + j)) for i in sites]
        rows.append([max(0, max(col) - 1) for col in zip(*pair, strict=True)])
    return rows


def iterate(rows, k):
    # The vector equals W**m times the m-th iterate after m passes.
    v = [0] * D
    for m in range(k):
        x = v + [W**m]
        v = [sum(a * b for a, b in zip(row, x, strict=True)) for row in rows]
    return v


def verify(n, rows):
    j, expected = CERTIFICATES[n - 1]
    result = iterate(rows, 3)[j]
    check(result == expected and 1000 * result > 1009 * W**3, f"step {n} obstruction")
    print(f"step {n}, field {j}: {result}/{W**3} > 1.009")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verified", type=Path, nargs="?",
                        default=Path(__file__).resolve().parents[1] / "verified")
    args = parser.parse_args()
    for n in range(1, 5):
        verify(n, lower_rows(*load(args.verified, n)))


if __name__ == "__main__":
    main()
