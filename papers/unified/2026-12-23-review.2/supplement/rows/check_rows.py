#!/usr/bin/env python3
"""Check all four decoded tables with Lean 4.31.0 and run negative controls."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

LEAN = Path(__file__).with_name("RowBridge.lean").resolve()
# SHA-256 of each uncompressed 16384 by 22 by 23 array of little-endian uint16.
DECODED = (
    "c62ebdc5658067cd827c6de3bd357f6718143714549ad910f40bd2162c6bbd37",
    "fbad3bf17a078ee74a21acbdd76cc8887b14662af9c8ce760d65a3793f3b769a",
    "98fbba08b677905679e3f06588169b291bdd59c7212b65714a49cca111eb4662",
    "3777cd4b6e38ed549f40edc45710221fbd353c55452424a9b15fde7ff6bfac86",
)
# Linear and affine maxima in the manuscript.
MAXIMA = ((50847, 65524), (25858, 65500), (17250, 65496), (17457, 65495))


def verify_bytes(n, data):
    if len(data) != 16384 * 22 * 46:
        raise ValueError("invalid array length")
    if hashlib.sha256(data).hexdigest() != DECODED[n-1]:
        raise ValueError("decoded digest mismatch")


def run(paths, reject=None):
    proc = subprocess.run(["lean", "--run", LEAN, *paths],
                          text=True, capture_output=True)
    log = proc.stdout + proc.stderr
    if reject is not None:
        if proc.returncode == 0 or reject not in log:
            raise RuntimeError(f"expected rejection {reject}\n{log}")
        print(f"rejected {reject}")
        return
    if proc.returncode:
        raise RuntimeError(log)
    print(log, end="")
    for theorem in ("sound", "specimen", "boundaries"):
        if f"'RowBridge.{theorem}' does not depend on any axioms" not in log:
            raise RuntimeError(f"check the axioms of {theorem}")
    for n, (q, p) in enumerate(MAXIMA, 1):
        expected = f"step {n} rows 360448 q {q} p {p} "
        if sum(line.startswith(expected) for line in log.splitlines()) != 1:
            raise RuntimeError(f"missing or incorrect result for step {n}")


def controls(paths):
    # All mutations are confined to a temporary copy of the first table.
    bad = paths[0].with_name("control.bin")
    data = bytearray(paths[0].read_bytes())
    data[0] ^= 1
    try:
        verify_bytes(1, data)
    except ValueError as err:
        if str(err) != "decoded digest mismatch":
            raise
        print("rejected changed byte by decoded digest")
    else:
        raise RuntimeError("digest control failed")
    data[0] ^= 1
    files = [bad, *paths[1:]]
    bad.write_bytes(data[:-1])
    run(files, "step 1 invalid byte count 16580607")
    # Send deliberately invalid data directly to Lean to exercise the scan.
    start = 46 * (2589 * 22 + 6)
    data[start+44:start+46] = (42298).to_bytes(2, "little")
    bad.write_bytes(data)
    run(files, "step 1 invalid row 56964 total 65536")
    data[start+44:start+46] = (42286).to_bytes(2, "little")
    # Swapping two coefficients preserves both sums.
    a, b = data[start:start+2], data[start+2:start+4]
    data[start:start+4] = b + a
    bad.write_bytes(data)
    run(files, "step 1 specimen mismatch")
    data[start:start+4] = a + b
    verify_bytes(1, data)
    # Force the final row to fail by one unit.
    data[-46:] = b"\xff\xff" + bytes(42) + b"\x02\x00"
    bad.write_bytes(data)
    run(files, "step 1 invalid row 360447 total 65537")


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B check_rows.py PATH_TO_VERIFIED")
    base = Path(sys.argv[1]).resolve(strict=True)
    sys.path.insert(0, str(base))
    import dataset
    if Path(dataset.__file__).resolve() != base / "dataset.py":
        raise RuntimeError("unexpected dataset module")
    with tempfile.TemporaryDirectory() as tmp:
        paths = []
        for n in range(1, 5):
            meta = dataset.read_json(f"exact{n}")
            if meta["n"] != n or meta["shape"] != [16384, 22, 23]:
                raise ValueError("invalid table metadata")
            data = dataset.compact(n, meta["raw_sha256"])
            verify_bytes(n, data)
            path = Path(tmp) / f"table{n}.bin"
            path.write_bytes(data)
            verify_bytes(n, path.read_bytes())
            paths.append(path)
            print(f"step {n} bytes {len(data)} sha256 {DECODED[n-1]}")
        controls(paths)
        run(paths)
    print("PASS 1441792 rows and 33161216 words")


if __name__ == "__main__":
    main()
