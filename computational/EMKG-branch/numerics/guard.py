"""Evaluate the jet jump using exact dyadic values of archived float64 states.
Python standard library only. Input files are opened read-only.
"""
import argparse
import ast
import csv
from fractions import Fraction as Q
import hashlib
from io import BytesIO
import math
from pathlib import Path
import re
import struct
from zipfile import ZipFile

PREFIX = "EMKG-independent-test-2026-12-13-states-"
SHA = [
    "e8088ecba0f3f606f229ad8de6922700f611aa190aaecf14ea168ab18bf56ddb",
    "1ca725757c4c2ee935bb881f8f0cf5ba62486e42b4fa2b610eec070e4ab2d4d6",
]
LABELS = ["gravity_X", "gravity_P", "centered_X", "rough_X",
          "matter_value", "scalar_difference", "raw_curl"]
# Every input is checked to be exactly representable at this scale.
BITS = 256
SCALE = 1 << BITS


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pi_interval():
    # Machin's identity, alternating sums through 13 and 14 terms.
    def partial(d, count):
        return sum(Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(count))
    lower = 16*partial(5, 14) - 4*partial(239, 13)
    upper = 16*partial(5, 13) - 4*partial(239, 14)
    require(3 < lower < upper < 4 and upper-lower < Q(1,10**18), "pi interval")
    return lower, upper


def scaled(v):
    num, den = v.as_integer_ratio()
    shift = BITS+1-den.bit_length()
    if shift < 0:
        raise ValueError("insufficient dyadic scale")
    return num << shift


def snapshots(raw, L, N):
    f = BytesIO(raw)
    require(f.read(8) == b"\x93NUMPY\x01\x00", "expected NPY 1.0")
    n, = struct.unpack("<H", f.read(2))
    header = ast.literal_eval(f.read(n).decode("ascii").strip())
    require(header == dict(descr="<f8", fortran_order=False, shape=(N+1,L,22)), "shape")
    frame = struct.Struct("<22d")
    for _ in range(N+1):
        yield [tuple(map(scaled, frame.unpack(f.read(frame.size)))) for _ in range(L)]
    require(not f.read(1), "trailing data")


def frob2(v):
    return sum(a*a for a in v) + v[3]*v[3]


def maxima(old, new):
    # Return integer numerators of squared maxima, without 1/h² or SCALE².
    # Signed neighbors and incoming links are periodic permutations under a
    # spatial maximum. It suffices to visit the forward edge at each site.
    rows = [tuple(a-b for a,b in zip(u,v)) for u,v in zip(new,old)]
    best = [0]*7
    for i, u in enumerate(rows):
        l, r = rows[i-1], rows[(i+1) % len(rows)]
        centered = [r[j]-l[j] for j in range(7)]
        rough = [r[j]+l[j]-2*u[j] for j in range(7)]
        sq = (frob2(u[:7]), frob2(u[11:18]), frob2(centered), frob2(rough),
              max(map(abs,u[7:11]+u[18:]))**2,
              max(abs(r[9]-u[9]),abs(r[10]-u[10]))**2,
              (r[8]-u[8])**2)
        for j, val in enumerate(sq):
            if val > best[j]:
                best[j] = val
    return [Q(v, SCALE**2*(4 if j in (2,3) else 1)) for j,v in enumerate(best)]


def classify(sq, h_lo, h_hi, k):
    direct = max(sq[0], sq[1], sq[4])
    diff = max(sq[2], sq[3], sq[5], sq[6])
    # Equivalent test for a given h > 0, with both sides nonnegative.
    def fits(h):
        r = max(direct, diff/h**2)-k
        return r <= 0 or r*r <= h
    if fits(h_lo):
        return "within"
    if not fits(h_hi):
        return "above"
    raise ArithmeticError("pi enclosure too wide")


def archive_states(folder):
    for number, digest in enumerate(SHA, start=1):
        file = folder / (PREFIX+str(number)+".zip")
        require(hashlib.sha256(file.read_bytes()).hexdigest() == digest, file.name)
        with ZipFile(file) as z:
            for name in z.namelist():
                m = re.fullmatch(r"states/L(\d+)_N(\d+)\.npy", name)
                if m:
                    yield int(m[1]), int(m[2]), z.read(name)


def run(folder, out):
    out.mkdir(exist_ok=True, parents=True)
    lo, hi = pi_interval()
    records = []
    summary = []
    for L, N, raw in archive_states(folder):
        k = Q(1,25*N)
        h = 2*math.pi/L
        budget = math.sqrt(math.sqrt(h)+float(k))
        frames = snapshots(raw,L,N)
        old = next(frames)
        block = []
        for i, new in enumerate(frames, 1):
            sq = maxima(old,new)
            old = new
            status = classify(sq,2*lo/L,2*hi/L,k)
            # Approximate columns below are for readability only.
            values = [math.sqrt(float(x))/(h if j in (2,3,5,6) else 1)
                      for j,x in enumerate(sq)]
            jump = max(values)
            block.append(dict(L=L,N=N,step=i,result=status,jump=jump,budget=budget,
                              ratio=jump/budget,dominant=LABELS[values.index(jump)],
                              **dict(zip(LABELS,values))))
        require(len(block) == N, "step count")
        records.extend(block)
        peak = max(block,key=lambda r:r["ratio"])
        above = sum(r["result"] == "above" for r in block)
        summary.append(dict(L=L,N=N,within=N-above,above=above,budget=budget,
                            peak_jump=peak["jump"],peak_ratio=peak["ratio"],
                            peak_step=peak["step"],dominant=peak["dominant"]))
    require(len(summary) == len({(r["L"],r["N"]) for r in summary}) == 37, "grid count")
    require(len(records)==1017, "total steps")
    for filename, rows in (("steps.csv",records), ("cases.csv",summary)):
        with (out/filename).open("w",newline="") as f:
            writer=csv.DictWriter(f, fieldnames=rows[0].keys(), lineterminator="\n")
            writer.writeheader()
            writer.writerows(sorted(rows,key=lambda a:(a["L"],a["N"])))
    within = sum(r["within"] for r in summary)
    complete = sum(r["above"] == 0 for r in summary)
    print(f"{within}/{len(records)} steps within budget. {complete}/{len(summary)} runs within at every step.")
    for row in summary:
        if row["above"]:
            print("Crossed",row["L"],row["N"],row["above"],row["peak_ratio"])


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path,help="Directory containing both raw ZIPs")
    parser.add_argument("out",type=Path,help="Output directory for steps.csv and cases.csv")
    args=parser.parse_args()
    run(args.folder,args.out)

