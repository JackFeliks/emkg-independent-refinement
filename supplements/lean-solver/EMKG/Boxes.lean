import EMKG.Guard

namespace EMKG

/-- Inclusion in a published dyadic box. Shared field radii may be broadcast
by the caller to a full state. The specified box, not a norm estimate, is used. -/
def inside (x c r : Int) : Bool :=
  decide (0 < r ∧ c - r ≤ x ∧ x ≤ c + r)

theorem inside_iff {x c r : Int} :
    inside x c r = true ↔ 0 < r ∧ (x-c).natAbs ≤ r.toNat := by
  simp only [inside,decide_eq_true_eq]
  omega

/-- If an exact (scaled) coordinate is known to lie in the same interval,
its distance from our computed coordinate is at most twice the radius. -/
theorem common_bound {x c r : Int} (ok : inside x c r = true)
    (z : Rat) (lo : (c : Rat) - r ≤ z) (hi : z ≤ (c : Rat) + r) :
    (x : Rat) - z ≤ (r : Rat) + r ∧ z - x ≤ (r : Rat) + r := by
  have h := of_decide_eq_true ok
  have a : (c : Rat) - r ≤ x := by exact_mod_cast h.2.1
  have b : (x : Rat) ≤ c + (r : Rat) := by exact_mod_cast h.2.2
  constructor <;> grind

def maxFraction (x c r : FloatArray) : Except String (Nat × Nat × Nat) := do
  if x.size != c.size || x.size != r.size || !Guard.validSize x.size then throw "shape"
  let mut num := 0
  let mut den := 1
  let mut peak := 0
  for i in [:x.size] do
    let a ← Guard.scaled x[i]!
    let b ← Guard.scaled c[i]!
    let w ← Guard.scaled r[i]!
    if !(inside a b w) then throw s!"outside coordinate {i}"
    let v := (a-b).natAbs
    if v*den > num*w.toNat then
      num := v
      den := w.toNat
      peak := i
  return (num,den,peak)
end EMKG
