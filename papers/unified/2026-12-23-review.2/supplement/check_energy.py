#!/usr/bin/env python3
"""Compare fresh Jet and MPFI outputs with the eight archived local diagnostics."""
import argparse
import hashlib
import json
import math
import struct
from fractions import Fraction as Q
from pathlib import Path

BASE = Path(__file__).resolve().parent / "verified"
N, D = 16384, 22
BOXES = [f"{kind}{n}" for kind in "SM" for n in range(1, 5)]
FIELDS = {
    "jet": "sites shift min_pivot max_dc max_bx max_ref max_qq max_qP",
    "mpfi": ("sites pad_override c0_lo i_min_c0 Lam_max_hi C_coeff_hi i_max_C "
             "Q_quad_full_hi i_max_Q Q_quad_alg_hi max_vel_qN_hi"),
}
INTEGERS = {"sites", "shift", "pad_override", "i_min_c0", "i_max_C", "i_max_Q"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(items):
    obj = dict(items)
    require(len(obj) == len(items), "duplicate JSON key")
    return obj


def invalid(token):
    raise ValueError(f"invalid JSON number {token}")


def read(path):
    obj = json.loads(path.read_bytes(), object_pairs_hook=unique, parse_constant=invalid)
    require(type(obj) is dict, f"{path.name} must contain one object")
    return obj


def number(x):
    require(type(x) in (float, int) and math.isfinite(x), "expected a finite number")
    require(float(x) == x, "integer is not representable in binary64")
    return float(x)


def inputs(run):
    records = (BASE / "diagnostics/input-digests.txt").read_bytes()
    require((run / "fresh.txt").read_bytes() == records, "input digest list")
    names = set()
    for line in records.decode("ascii").splitlines():
        name, center, width = line.split()
        require(name in {f"{box}.bin" for box in BOXES} and name not in names, "input name")
        names.add(name)
        raw = (run / "inputs" / name).read_bytes()
        half = N * D * 8
        require(len(raw) == 2 * half, f"{name} size")
        for data, digest in [(raw[:half], center), (raw[half:], width)]:
            require(hashlib.sha256(data).hexdigest() == digest, f"{name} digest")
        require(all(math.isfinite(x) for x, in struct.iter_unpack("<d", raw)), f"{name} data")
        require(all(x > 0 for x, in struct.iter_unpack("<d", raw[half:])), f"{name} widths")
    require(len(names) == len(BOXES), "incomplete inputs")


def output(folder, box, program, reference):
    tag = f"{box}.{program}"
    require((folder / f"{tag}.exit").read_bytes() == b"0\n", f"{tag} exit status")
    require((folder / f"{tag}.err").read_bytes() == b"", f"{tag} stderr")
    got = read(folder / f"{tag}.json")
    require(set(got) == set(reference) == set(FIELDS[program].split()), f"{tag} fields")
    for key, x in got.items():
        y = reference[key]
        if key in INTEGERS:
            require(type(x) is type(y) is int and x == y, f"{tag} {key}")
            if key.startswith("i_"):
                require(0 <= x < N, f"{tag} index")
        else:
            require(number(x).hex() == number(y).hex(), f"{tag} {key}")
    require(got["sites"] == N, f"{tag} sites")
    return got


def ratio(box, jet, mpfi, rec):
    require(jet["shift"] == 27 and jet["min_pivot"] > 0, "shift or pivot")
    require(mpfi["pad_override"] == -1 and mpfi["c0_lo"] > 0, "widths or coercivity")
    j = {k: Q(v) for k, v in jet.items()}
    m = {k: Q(v) for k, v in mpfi.items()}
    lam, gamma = m["Lam_max_hi"], Q(46, 5)
    alg = 2 * j["shift"] * lam
    diff = lam * (m["C_coeff_hi"] + 1) * j["max_ref"] / gamma
    comm = lam * (j["max_qq"] / gamma + j["max_qP"]) + (j["max_dc"] + j["max_bx"]) / 2
    total = alg + diff + comm + m["Q_quad_full_hi"]
    exact = total / m["c0_lo"]
    require(exact == Q(rec["ratio_exact"]), "exact ratio")
    for key, value in (("D_alg_hi", alg), ("D_diff_hi", diff), ("D_comm_hi", comm),
                       ("D0_hi", total), ("ratio_hi", exact)):
        hi = number(rec[key])
        require(Q(math.nextafter(hi, -math.inf)) < value <= Q(hi), f"{key} rounding")
    cap = Q("65.302754" if box.startswith("S") else "64.846446")
    require(Q(rec["ratio_hi"]) < cap < 100 and rec["below_100"] is True, "ratio bound")


def pivots(folder, box, jet, record):
    output(folder, box, "jet", jet)
    raw = (folder / f"{box}.pivot").read_bytes()
    item = struct.Struct("<iidd")
    require(record["sites"] == N and record["pivots"] == N * D, "pivot counts")
    require(len(raw) == item.size * N * D, "trace size")
    minima = [math.inf] * D
    for n, (i, k, lo, hi) in enumerate(item.iter_unpack(raw)):
        require((i, k) == divmod(n, D), "pivot order")
        require(0 < lo <= hi and math.isfinite(hi), "pivot interval")
        minima[k] = min(minima[k], lo)
    require(minima == record["minima"] and min(minima) == jet["min_pivot"], "minima")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="directory with inputs and both output sets")
    parser.add_argument("--traces", type=Path, help="optional directory with traced Jet results")
    args = parser.parse_args()
    inputs(args.run)
    records = read(BASE / "data/pivots.json") if args.traces else {}
    for box in BOXES:
        try:
            rec = read(BASE / f"data/{box}_conservative.json")
            require(rec["label"] == box, "label")
            jet = output(args.run, box, "jet", rec["check"])
            mpfi = output(args.run, box, "mpfi", rec["mpfi"])
            ratio(box, jet, mpfi, rec)
            if args.traces:
                pivots(args.traces, box, jet, records[box])
            print(box, "min_pivot", jet["min_pivot"], "ratio_hi", rec["ratio_hi"])
        except (KeyError, OSError, TypeError, ArithmeticError, ValueError) as exc:
            raise SystemExit(f"{box} failed: {exc}") from exc
    print("Matched 16 outputs, 152 fields and 8 exact local ratios.")
    if args.traces:
        print("Checked 2,883,584 positive pivot intervals and 176 column minima.")


if __name__ == "__main__":
    main()
