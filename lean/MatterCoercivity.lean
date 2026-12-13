import MatterLift
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The physical principal matter symmetrizer. The ordered two-form pairing
has weight one half. No relation between components is needed in the
estimate, so it applies to differentiated errors as well as compatible fields.
-/
noncomputable section
namespace EMKG.MatterCoercivity
open Repair.Midpoint Repair.Midpoint.Gauge Matrix
open scoped Kronecker

variable {ι J : Type*}

section Algebra
variable [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- Positivity of the magnetic block follows from positivity of the inverse
metric, without an extra hypothesis on the induced action on two-forms. -/
theorem tensor_mono (A B : Matrix J J ℝ) (ha : A.PosSemidef) (hd : (B-A).PosSemidef) :
    ((B ⊗ₖ B) - (A ⊗ₖ A)).PosSemidef := by
  have hb : B.PosSemidef := by simpa using hd.add ha
  have h := (hd.kronecker hb).add (ha.kronecker hd)
  have he : (B ⊗ₖ B) - (A ⊗ₖ A) = ((B-A) ⊗ₖ B) + (A ⊗ₖ (B-A)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
    ring
  rw [he]
  exact h

theorem tensor_lower (A : Matrix J J ℝ) (r : ℝ) (hr : 0 ≤ r)
    (ha : (A - r • (1 : Matrix J J ℝ)).PosSemidef) :
    ((A ⊗ₖ A) - r^2 • (1 : Matrix (J × J) (J × J) ℝ)).PosSemidef := by
  have h := tensor_mono _ A (PosSemidef.one.smul hr) ha
  rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul, ← pow_two] at h
  exact h

theorem tensor_upper (A : Matrix J J ℝ) (R : ℝ) (ha : A.PosSemidef)
    (hR : (R • (1 : Matrix J J ℝ) - A).PosSemidef) :
    (R^2 • (1 : Matrix (J × J) (J × J) ℝ) - (A ⊗ₖ A)).PosSemidef := by
  have h := tensor_mono A _ ha hR
  rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul, ← pow_two] at h
  exact h

omit [DecidableEq J] in
theorem form_mono (A B : Matrix J J ℝ) (hd : (B-A).PosSemidef) (u : J → ℝ) :
    u ⬝ᵥ (A *ᵥ u) ≤ u ⬝ᵥ (B *ᵥ u) := by
  have h := hd.dotProduct_mulVec_nonneg u
  rw [star_trivial, sub_mulVec, dotProduct_sub] at h
  exact sub_nonneg.mp h

def Range (A : Matrix J J ℝ) (r R : ℝ) : Prop :=
  (A - r • (1 : Matrix J J ℝ)).PosSemidef ∧ (R • (1 : Matrix J J ℝ) - A).PosSemidef

theorem form_bounds (A : Matrix J J ℝ) (r R : ℝ) (ha : Range A r R) (u : J → ℝ) :
    r * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u) ∧ u ⬝ᵥ (A *ᵥ u) ≤ R * (u ⬝ᵥ u) := by
  constructor
  · simpa only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using form_mono _ _ ha.1 u
  · simpa only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using form_mono _ _ ha.2 u

omit [DecidableEq J] in
theorem square_nonneg (u : J → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

end Algebra

abbrev I := Fin 3
abbrev Face := I × I

structure Fields (ι : Type*) where
  p : ι → Plane
  E : I → ι → ℝ
  w : I → ι → Plane
  b : Face → ι → ℝ

def facePerm (T : Shifts ι) (a : Face) : Equiv.Perm ι :=
  (T a.2).symm.trans (T a.1).symm

def translated (T : Shifts ι) (z : Fields ι) : Fields ι where
  p := z.p
  E i x := z.E i ((T i).symm x)
  w i x := z.w i ((T i).symm x)
  b a x := z.b a (facePerm T a x)

def square (z : Fields ι) (x : ι) : ℝ :=
  dot (z.p x) (z.p x) +
  (∑ i, z.E i x * z.E i x) +
  (∑ i, (z.w i x).1 * (z.w i x).1) +
  (∑ i, (z.w i x).2 * (z.w i x).2) +
  (∑ a, z.b a x * z.b a x) / 2

def vertex (g : Background ι) (z : Fields ι) (x : ι) : ℝ :=
  let q := Matrix.of (g.q x)
  let m := Matrix.of (g.inv x)
  let E := fun i => z.E i x
  let r := fun i => (z.w i x).1
  let s := fun i => (z.w i x).2
  let b := fun a => z.b a x
  g.lapse x / g.volume x * (dot (z.p x) (z.p x) + E ⬝ᵥ (q *ᵥ E)) +
    g.lapse x * g.volume x *
      (r ⬝ᵥ (m *ᵥ r) + s ⬝ᵥ (m *ᵥ s) + b ⬝ᵥ ((m ⊗ₖ m) *ᵥ b) / 2)

def energy [Fintype ι] (T : Shifts ι) (g : Background ι) (z : Fields ι) :=
  ((∑ x, vertex g z x) + (∑ x, vertex g (translated T z) x)) / 2

theorem translation_isometry [Fintype ι] (T : Shifts ι) (z : Fields ι) :
    (∑ x, square (translated T z) x) = ∑ x, square z x := by
  have hs {K : Type} [Fintype K] (P : K → Equiv.Perm ι) (u : K → ι → ℝ) :
      (∑ x, ∑ i, u i (P i x) * u i (P i x)) = ∑ x, ∑ i, u i x * u i x := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => u i x * u i x)]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (P i) (fun x => u i x * u i x)
  simp only [square, translated, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hs (fun i : I => (T i).symm) z.E, hs (fun i : I => (T i).symm) (fun i x => (z.w i x).1),
    hs (fun i : I => (T i).symm) (fun i x => (z.w i x).2), hs (facePerm T) z.b]

/-- Uniform margins for both metric tensors and both lapse coefficients.
No comparison of the shift to the lapse enters the constants. -/
structure Margins (g : Background ι) (r R δ D : ℝ) : Prop where
  rpos : 0 < r
  rsmall : r ≤ 1
  Rlarge : 1 ≤ R
  δpos : 0 < δ
  metric : ∀ x, Range (Matrix.of (g.q x)) r R
  inverse : ∀ x, Range (Matrix.of (g.inv x)) r R
  momentum : ∀ x, δ ≤ g.lapse x / g.volume x ∧ g.lapse x / g.volume x ≤ D
  spatial : ∀ x, δ ≤ g.lapse x * g.volume x ∧ g.lapse x * g.volume x ≤ D

private theorem scale_bounds {a b k l δ D c : ℝ} (ha : 0 ≤ a)
    (hk : 0 ≤ k) (hδ : 0 ≤ δ) (hc : δ ≤ c ∧ c ≤ D)
    (hb : k*a ≤ b ∧ b ≤ l*a) :
    (δ*k)*a ≤ c*b ∧ c*b ≤ (D*l)*a := by
  have hp := hδ.trans hc.1
  have hq := (mul_nonneg hk ha).trans hb.1
  rw [mul_assoc, mul_assoc]
  exact ⟨mul_le_mul hc.1 hb.1 (mul_nonneg hk ha) hp,
    mul_le_mul hc.2 hb.2 hq (hp.trans hc.2)⟩

theorem vertex_bounds (g : Background ι) (z : Fields ι) (x : ι) {r R δ D : ℝ}
    (m : Margins g r R δ D) :
    δ*r^2 * square z x ≤ vertex g z x ∧ vertex g z x ≤ D*R^2 * square z x := by
  let q := Matrix.of (g.q x)
  let a := Matrix.of (g.inv x)
  let p := dot (z.p x) (z.p x)
  let E := fun i => z.E i x
  let u := fun i => (z.w i x).1
  let v := fun i => (z.w i x).2
  let b := fun i => z.b i x
  have hp : 0 ≤ p := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hlo : r^2 ≤ r := by nlinarith [m.rpos, m.rsmall]
  have hhi : R ≤ R^2 := by nlinarith [m.Rlarge]
  have bound (A : Matrix I I ℝ) (hA : Range A r R) (w : I → ℝ) :
      r^2 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w) ∧ w ⬝ᵥ (A *ᵥ w) ≤ R^2 * (w ⬝ᵥ w) := by
    obtain ⟨h₁,h₂⟩ := form_bounds A r R hA w
    exact ⟨(mul_le_mul_of_nonneg_right hlo (square_nonneg w)).trans h₁,
      h₂.trans (mul_le_mul_of_nonneg_right hhi (square_nonneg w))⟩
  have ha : a.PosSemidef := by
    have H := (m.inverse x).1.add (PosSemidef.one.smul m.rpos.le)
    simpa [a] using H
  have hb : Range (a ⊗ₖ a) (r^2) (R^2) :=
    ⟨tensor_lower a r m.rpos.le (m.inverse x).1, tensor_upper a R ha (m.inverse x).2⟩
  have hp' : r^2 * p ≤ p ∧ p ≤ R^2 * p := by
    constructor
    · exact mul_le_of_le_one_left hp (hlo.trans m.rsmall)
    · exact le_mul_of_one_le_left hp (m.Rlarge.trans hhi)
  have P := scale_bounds hp (sq_nonneg r) m.δpos.le (m.momentum x) hp'
  have E' := scale_bounds (square_nonneg E) (sq_nonneg r) m.δpos.le (m.momentum x)
    (bound q (m.metric x) E)
  have U := scale_bounds (square_nonneg u) (sq_nonneg r) m.δpos.le (m.spatial x)
    (bound a (m.inverse x) u)
  have V := scale_bounds (square_nonneg v) (sq_nonneg r) m.δpos.le (m.spatial x)
    (bound a (m.inverse x) v)
  have B := scale_bounds (square_nonneg b) (sq_nonneg r) m.δpos.le (m.spatial x)
    (form_bounds _ _ _ hb b)
  change δ*r^2 * (p + E ⬝ᵥ E + u ⬝ᵥ u + v ⬝ᵥ v + b ⬝ᵥ b / 2) ≤
      g.lapse x / g.volume x * (p + E ⬝ᵥ (q *ᵥ E)) +
      g.lapse x * g.volume x * (u ⬝ᵥ (a *ᵥ u) + v ⬝ᵥ (a *ᵥ v) + b ⬝ᵥ ((a ⊗ₖ a) *ᵥ b) / 2) ∧
    g.lapse x / g.volume x * (p + E ⬝ᵥ (q *ᵥ E)) +
      g.lapse x * g.volume x * (u ⬝ᵥ (a *ᵥ u) + v ⬝ᵥ (a *ᵥ v) + b ⬝ᵥ ((a ⊗ₖ a) *ᵥ b) / 2) ≤
    D*R^2 * (p + E ⬝ᵥ E + u ⬝ᵥ u + v ⬝ᵥ v + b ⬝ᵥ b / 2)
  constructor
  · linarith only [P.1, E'.1, U.1, V.1, B.1]
  · linarith only [P.2, E'.2, U.2, V.2, B.2]

theorem averaged_bounds [Fintype ι] (T : Shifts ι) (g : Background ι) (z : Fields ι)
    {r R δ D : ℝ} (m : Margins g r R δ D) :
    δ*r^2 * (∑ x, square z x) ≤ energy T g z ∧
      energy T g z ≤ D*R^2 * (∑ x, square z x) := by
  have bounds (w : Fields ι) :
      δ*r^2 * (∑ x, square w x) ≤ ∑ x, vertex g w x ∧
      (∑ x, vertex g w x) ≤ D*R^2 * (∑ x, square w x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun x _ => (vertex_bounds g w x m).1,
      Finset.sum_le_sum fun x _ => (vertex_bounds g w x m).2⟩
  have h := bounds (translated T z)
  rw [translation_isometry] at h
  unfold energy
  constructor
  · linarith only [(bounds z).1, h.1]
  · linarith only [(bounds z).2, h.2]

/-- Isolate the principal quadratic lapse term in the independent coordinates
of the smooth signed density. This is a slot restriction, not a claim that
the restricted slots come from a compatible canonical configuration. -/
def principalSigned (z : Fields ι) (x : ι) : MatterLift.Signed :=
  ((0, fun i => z.E i x), (0, fun i => z.w i x), fun i j => z.b (i,j) x)

def principalSlots (T : Shifts ι) (z : Fields ι) (x : ι) : MatterLift.Slots :=
  ((0, z.p x), principalSigned z x, principalSigned (translated T z) x)

private theorem pair_sum [Fintype J] (M : Matrix J J ℝ) (u : J → ℝ) :
    u ⬝ᵥ (M *ᵥ u) = ∑ i, ∑ j, M i j * u i * u j := by
  rw [dot_mulVec_eq_sum_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem w_sum (M : Matrix I I ℝ) (u : I → Plane) :
    (∑ i, ∑ j, M i j * dot (u i) (u j)) =
      (fun i => (u i).1) ⬝ᵥ (M *ᵥ (fun i => (u i).1)) +
      (fun i => (u i).2) ⬝ᵥ (M *ᵥ (fun i => (u i).2)) := by
  simp only [dot, mul_add, ← mul_assoc, Finset.sum_add_distrib, pair_sum]

theorem vertex_restriction (g : Background ι) (z : Fields ι) (x : ι) (e : ℝ) :
    2 * MatterLift.orientedEnergy e g.mass 0 (g.q x) (g.inv x) (g.volume x)
      (g.lapse x) 0 0 (z.p x) (principalSigned z x) = vertex g z x := by
  have hw : (∑ i, ∑ j, g.inv x i j * dot (z.w i x) (z.w j x)) =
      (fun i => (z.w i x).1) ⬝ᵥ ((Matrix.of (g.inv x)) *ᵥ (fun i => (z.w i x).1)) +
      (fun i => (z.w i x).2) ⬝ᵥ ((Matrix.of (g.inv x)) *ᵥ (fun i => (z.w i x).2)) :=
    w_sum (Matrix.of (g.inv x)) (fun i => z.w i x)
  have hw0 (u : Plane) : MatterLift.scalarReadout e 0 0 0 u = u := by
    ext <;> simp [MatterLift.scalarReadout]
  have hb (b : ℝ) : MatterLift.magneticReadout e 0 b = b := by
    simp [MatterLift.magneticReadout, dslope_same, Real.deriv_sin]
  have hd : dot 0 0 = 0 := by simp [dot]
  simp only [MatterLift.orientedEnergy, principalSigned, Pi.zero_apply, hw0, hb, hd,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero, hw, vertex]
  simp only [pair_sum, Fintype.sum_prod_type, kronecker_apply, Matrix.of_apply]
  ring

/-- S₀ is precisely twice the zero-mesh quadratic lapse density restricted
to those slots. No bound on the actual shift of g is required. -/
theorem energy_restriction [Fintype ι] (T : Shifts ι) (g : Background ι) (z : Fields ι) (e : ℝ) :
    energy T g z = 2 * ∑ x, MatterLift.localEnergy e g.mass 0 (g.q x) (g.inv x)
      (g.volume x) (g.lapse x) 0 (principalSlots T z x) := by
  simp only [energy, MatterLift.localEnergy, principalSlots, neg_zero, ← Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← vertex_restriction g z x e, ← vertex_restriction g (translated T z) x e]
  rw [show (translated T z).p x = z.p x from rfl]
  ring

/-- Uniform in the finite family of difference words. Each field here can
be an independently differentiated error with no curl hypothesis. -/
theorem sum_bounds [Fintype ι] {K : Type*} (T : Shifts ι) (g : Background ι)
    (S : Finset K) (z : K → Fields ι) {r R δ D : ℝ} (m : Margins g r R δ D) :
    δ*r^2 * (∑ k ∈ S, ∑ x, square (z k) x) ≤ ∑ k ∈ S, energy T g (z k) ∧
      (∑ k ∈ S, energy T g (z k)) ≤ D*R^2 * (∑ k ∈ S, ∑ x, square (z k) x) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => (averaged_bounds T g (z k) m).1,
    Finset.sum_le_sum fun k _ => (averaged_bounds T g (z k) m).2⟩

end EMKG.MatterCoercivity
#print axioms EMKG.MatterCoercivity.averaged_bounds
#print axioms EMKG.MatterCoercivity.energy_restriction
#print axioms EMKG.MatterCoercivity.sum_bounds
