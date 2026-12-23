"""Verify the strict finite inequalities in the discrete flux proposition."""
from fractions import Fraction as Q
import hashlib
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent / "verified"))
import dataset
from seed import bounds


def check(ok, message):
    if not ok:
        raise ValueError(message)


def verify(step, site, high, low, threshold):
    check({site + 1, site - 1} == {high, low}, "neighbor indices")
    fmt = dataset.FLOAT
    x = dataset.state(step - 1)
    y = dataset.state(step)
    check(len(x) == len(y) == 16384 * fmt.size, "state length")
    mid = b"".join(fmt.pack(*[(v + w) / 2 for v, w in zip(u, t)])
                   for u, t in zip(fmt.iter_unpack(x), fmt.iter_unpack(y)))
    check(hashlib.sha256(mid).hexdigest() == dataset.read_json("centres")[step]["mid"],
          "midpoint center")
    _, _, radii, _ = dataset.radii(step)

    def speed(index, sign):
        center = fmt.unpack_from(mid, index * fmt.size)
        xx, yy, xy, alpha = [Q(center[j]) + sign * direction * Q(radii[j], dataset.W)
                              for j, direction in ((0,-1), (1,-1), (3,-1), (4,1))]
        check(min(xx, yy, alpha, xx * yy - xy * xy) > 0, "domain")
        return alpha * alpha / (xx - xy * xy / yy)

    gap = speed(high, 1) - speed(low, -1)
    _, h_hi = bounds()
    recorded = Q(dataset.read_json(f"M{step}_conservative")["check"]["max_dc"])
    check(h_hi > 0 and gap > 0 and recorded > 0, "sign")
    difference = gap / (2 * h_hi) - recorded
    check(difference > Q(threshold), "strict flux inequality")
    print(f"M{step} at {site}: strict excess > {threshold}")


if __name__ == "__main__":
    verify(1, 2640, 2639, 2641, "2.89e-11")
    verify(2, 985, 986, 984, "1.71e-10")
