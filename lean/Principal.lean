import MatterCore
import MatterCoercivity
import Full
import Mathlib

/-!
Strict positivity on the independent high matter slots. Both signed copies
use all nine ordered magnetic entries. Completing the square for the
electric coupling therefore requires a stronger shift bound than on
antisymmetric two-forms alone.
-/

noncomputable section
namespace EMKG.Full
open Matrix Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Kronecker

/-- Sufficient shift bound on the entire unprojected tensor fibre. -/
def SmallShift (X : V) : Prop :=
  2 * (shift X ⬝ᵥ (q X *ᵥ shift X)) < N X ^ 2

private theorem form_pos {J : Type*} [Fintype J] {A : Matrix J J ℝ}
    (ha : A.PosDef) {x : J → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa only [star_trivial] using ha.dotProduct_mulVec_pos hx

private theorem form_nonneg {J : Type*} [Fintype J] {A : Matrix J J ℝ}
    (ha : A.PosDef) (x : J → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  simpa only [star_trivial] using ha.posSemidef.dotProduct_mulVec_nonneg x

/-- Four times the second diagonal coefficient times the mixed form
is a positive square plus the scalar Schur complement. -/
private theorem complete {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℝ) (ha : A.PosDef) (hi : A * B = 1) (u z : J → ℝ)
    (k : ℝ) :
    ((2*k) • z + B *ᵥ u) ⬝ᵥ (A *ᵥ ((2*k) • z + B *ᵥ u)) =
      4*k^2 * (z ⬝ᵥ (A *ᵥ z)) + 4*k * (u ⬝ᵥ z) + u ⬝ᵥ (B *ᵥ u) := by
  have ht : Aᵀ = A := by simpa using ha.isHermitian.eq
  have hA : A *ᵥ (B *ᵥ u) = u := by rw [mulVec_mulVec, hi, one_mulVec]
  have hcross : (B *ᵥ u) ⬝ᵥ (A *ᵥ z) = u ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, hA]
  simp only [mulVec_add, mulVec_smul, hA, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hcross, dotProduct_comm z u, dotProduct_comm (B *ᵥ u) u]
  ring

private theorem block {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℝ) (ha : A.PosDef) (hi : A * B = 1) (u z : J → ℝ)
    (c k p d : ℝ) (hk : 0 < k) (hp : 0 ≤ p) (hgap : d < 4*c*k)
    (hu : u ⬝ᵥ (B *ᵥ u) = d*p) (hzero : p = 0 → u = 0) :
    0 ≤ c*p + k * (z ⬝ᵥ (A *ᵥ z)) + u ⬝ᵥ z ∧
      (c*p + k * (z ⬝ᵥ (A *ᵥ z)) + u ⬝ᵥ z = 0 → p = 0 ∧ z = 0) := by
  rcases hp.eq_or_lt with he | hp'
  · have h := hzero he.symm
    rw [← he, h, mul_zero, zero_add, zero_dotProduct, add_zero]
    refine ⟨mul_nonneg hk.le (form_nonneg ha z), fun heq => ⟨rfl, ?_⟩⟩
    by_contra hn
    exact (mul_pos hk (form_pos ha hn)).ne' heq
  · have hn := form_nonneg ha ((2*k) • z + B *ᵥ u)
    rw [complete A B ha hi u z k, hu] at hn
    have H : 0 < 4*k * (c*p + k * (z ⬝ᵥ (A *ᵥ z)) + u ⬝ᵥ z) := by
      linarith only [hn, mul_pos (sub_pos.mpr hgap) hp']
    have hv := pos_of_mul_pos_right H (by positivity)
    exact ⟨hv.le, fun h => (hv.ne' h).elim⟩

private abbrev Face := Fin 3 × Fin 3
private def outer (β E : Fin 3 → ℝ) (a : Face) := β a.1 * E a.2

private theorem tensor_eval (Q : Mat) (β E : Fin 3 → ℝ) :
    outer β E ⬝ᵥ ((Q ⊗ₖ Q) *ᵥ outer β E) = (β ⬝ᵥ (Q *ᵥ β)) * (E ⬝ᵥ (Q *ᵥ E)) := by
  have ht : (Q ⊗ₖ Q) *ᵥ outer β E = outer (Q *ᵥ β) (Q *ᵥ E) := by
    funext ⟨i,j⟩
    simp only [outer, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [ht]
  simp only [dotProduct, Fintype.sum_prod_type, outer, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private def scalarBlock (X : V) (p : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  N X / (2 * vol X) * p^2 + N X * vol X / 2 * (w ⬝ᵥ ((q X)⁻¹ *ᵥ w)) +
    (p • shift X) ⬝ᵥ w

private def fieldBlock (X : V) (E : Fin 3 → ℝ) (b : Face → ℝ) : ℝ :=
  N X / (2 * vol X) * (E ⬝ᵥ (q X *ᵥ E)) +
    N X * vol X / 4 * (b ⬝ᵥ (((q X)⁻¹ ⊗ₖ (q X)⁻¹) *ᵥ b)) + outer (shift X) E ⬝ᵥ b

private theorem scalar_block (X : V) (hq : (q X).PosDef) (hN : 0 < N X)
    (hs : SmallShift X) (p : ℝ) (w : Fin 3 → ℝ) :
    0 ≤ scalarBlock X p w ∧ (scalarBlock X p w = 0 → p = 0 ∧ w = 0) := by
  have hv : 0 < vol X := Real.sqrt_pos.mpr hq.det_pos
  have hgap : shift X ⬝ᵥ (q X *ᵥ shift X) <
      4 * (N X / (2 * vol X)) * (N X * vol X / 2) := by
    rw [show 4 * (N X / (2 * vol X)) * (N X * vol X / 2) = N X ^ 2 by
      field_simp; ring]
    unfold SmallShift at hs
    linarith only [hs, form_nonneg hq (shift X)]
  have he : (p • shift X) ⬝ᵥ (q X *ᵥ (p • shift X)) =
      (shift X ⬝ᵥ (q X *ᵥ shift X)) * p^2 := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hi := nonsing_inv_mul (q X) (isUnit_iff_ne_zero.mpr hq.det_pos.ne')
  have H := block _ _ hq.inv hi (p • shift X) w _ _ _ _ (by positivity) (sq_nonneg p)
    hgap he (fun h => by rw [sq_eq_zero_iff.mp h, zero_smul])
  exact ⟨H.1, fun h => ⟨sq_eq_zero_iff.mp (H.2 h).1, (H.2 h).2⟩⟩

private theorem field_block (X : V) (hq : (q X).PosDef) (hN : 0 < N X)
    (hs : SmallShift X) (E : Fin 3 → ℝ) (b : Face → ℝ) :
    0 ≤ fieldBlock X E b ∧ (fieldBlock X E b = 0 → E = 0 ∧ b = 0) := by
  have hv : 0 < vol X := Real.sqrt_pos.mpr hq.det_pos
  have hgap : shift X ⬝ᵥ (q X *ᵥ shift X) <
      4 * (N X / (2 * vol X)) * (N X * vol X / 4) := by
    rw [show 4 * (N X / (2 * vol X)) * (N X * vol X / 4) = N X ^ 2 / 2 by
      field_simp]
    unfold SmallShift at hs
    linarith only [hs]
  have hi := nonsing_inv_mul (q X) (isUnit_iff_ne_zero.mpr hq.det_pos.ne')
  have hK : ((q X)⁻¹ ⊗ₖ (q X)⁻¹) * (q X ⊗ₖ q X) = 1 := by
    rw [← mul_kronecker_mul, hi, one_kronecker_one]
  have hz (h : E ⬝ᵥ (q X *ᵥ E) = 0) : E = 0 := by
    by_contra hn
    exact (form_pos hq hn).ne' h
  have H := block _ _ (hq.inv.kronecker hq.inv) hK (outer (shift X) E) b _ _ _ _
    (by positivity) (form_nonneg hq E) hgap (tensor_eval _ _ _) (fun h => by
      funext a
      simp only [outer, hz h, Pi.zero_apply, mul_zero])
  exact ⟨H.1, fun h => ⟨hz (H.2 h).1, (H.2 h).2⟩⟩

private theorem pair_sum {J : Type*} [Fintype J] (M : Matrix J J ℝ) (u : J → ℝ) :
    u ⬝ᵥ (M *ᵥ u) = ∑ i, ∑ j, M i j * u i * u j := by
  rw [dot_mulVec_eq_sum_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem shift_pair (β E : Fin 3 → ℝ) (p : Plane) (w : Fin 3 → Plane)
    (b : Fin 3 → Fin 3 → ℝ) :
    (∑ i, β i * ((∑ j, E j * b i j) + dot p (w i))) =
      outer β E ⬝ᵥ (fun z => b z.1 z.2) + (p.1 • β) ⬝ᵥ (fun i => (w i).1) +
        (p.2 • β) ⬝ᵥ (fun i => (w i).2) := by
  simp only [dot, outer, dotProduct, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_comm, mul_left_comm]
  ring

private def oriented (X : V) (e μ : ℝ) (p : Plane) (s : MatterLift.Signed) : ℝ :=
  MatterLift.orientedEnergy e μ 0 (q X) (inv X) (vol X) (N X) (shift X) 0 p s

private theorem oriented_eq (X : V) (e μ : ℝ) (p : Plane) (s : MatterLift.Signed)
    (ha : s.1.1 = 0) :
    oriented X e μ p s =
      fieldBlock X s.1.2 (fun z => s.2.2 z.1 z.2) +
      scalarBlock X p.1 (fun i => (s.2.1.2 i).1) +
      scalarBlock X p.2 (fun i => (s.2.1.2 i).2) := by
  have hw (u d : Plane) : MatterLift.scalarReadout e 0 0 u d = d := by
    ext <;> simp [MatterLift.scalarReadout]
  have hb (b : ℝ) : MatterLift.magneticReadout e 0 b = b := by
    simp [MatterLift.magneticReadout, dslope_same, Real.deriv_sin]
  have hd : dot 0 0 = 0 := by simp [dot]
  simp only [oriented, MatterLift.orientedEnergy, ha, Pi.zero_apply, hw, hb, hd,
    mul_zero, add_zero, shift_pair]
  simp only [scalarBlock, fieldBlock, pair_sum, Fintype.sum_prod_type, kronecker_apply,
    Physical.inv, dot, mul_add, ← mul_assoc, Finset.sum_add_distrib]
  ring

private theorem oriented_positive (X : V) (e μ : ℝ) (p : Plane) (s : MatterLift.Signed)
    (hq : (q X).PosDef) (hN : 0 < N X) (hs : SmallShift X)
    (ha : s.1.1 = 0) (hu : s.2.1.1 = 0) :
    0 ≤ oriented X e μ p s ∧ (oriented X e μ p s = 0 → p = 0 ∧ s = 0) := by
  have he := field_block X hq hN hs s.1.2 (fun z => s.2.2 z.1 z.2)
  have hr := scalar_block X hq hN hs p.1 (fun i => (s.2.1.2 i).1)
  have hi := scalar_block X hq hN hs p.2 (fun i => (s.2.1.2 i).2)
  rw [oriented_eq X e μ p s ha]
  refine ⟨add_nonneg (add_nonneg he.1 hr.1) hi.1, fun h => ?_⟩
  have h₀ := (add_eq_zero_iff_of_nonneg (add_nonneg he.1 hr.1) hi.1).mp h
  have h₁ := (add_eq_zero_iff_of_nonneg he.1 hr.1).mp h₀.1
  obtain ⟨hE,hb⟩ := he.2 h₁.1
  obtain ⟨hp,hw⟩ := hr.2 h₁.2
  obtain ⟨hp',hw'⟩ := hi.2 h₀.2
  refine ⟨Prod.ext hp hp', Prod.ext (Prod.ext ha hE) (Prod.ext (Prod.ext hu ?_) ?_)⟩
  · funext i
    exact Prod.ext (congrFun hw i) (congrFun hw' i)
  · funext i j
    exact congrFun hb (i,j)

/-- Strict positivity for every nonzero high direction, with the two
signed copies varying independently and p shared between them. -/
theorem principal_positive (e μ : ℝ) (j w : Jet)
    (hq : (q j.2.1.1).PosDef) (hN : 0 < N j.2.1.1) (hs : SmallShift j.2.1.1)
    (hi : High w) (hw : w ≠ 0) : 0 < mat e μ (0,j.2.1,w.2.2) := by
  obtain ⟨h0,hg,hφ,ha,hu,ha',hu'⟩ := hi
  have h₁ := oriented_positive _ e μ w.2.2.1.2 w.2.2.2.1 hq hN hs ha hu
  have h₂ := oriented_positive _ e μ w.2.2.1.2 w.2.2.2.2 hq hN hs ha' hu'
  simp only [mat, MatterLift.localEnergy, hφ, neg_zero]
  apply div_pos _ (by norm_num)
  apply (add_nonneg h₁.1 h₂.1).lt_of_ne
  intro h
  have hzero := (add_eq_zero_iff_of_nonneg h₁.1 h₂.1).mp h.symm
  obtain ⟨hp,hplus⟩ := h₁.2 hzero.1
  have hminus := (h₂.2 hzero.2).2
  exact hw (Prod.ext h0 (Prod.ext hg (Prod.ext (Prod.ext hφ hp) (Prod.ext hplus hminus))))

/-- For prescribed electric variation E, choose the magnetic variation
that cancels the completed square on the full ordered tensor space. -/
private def minimizingField (X : V) (E : Fin 3 → ℝ) : Face → ℝ :=
  -((2 * (N X * vol X / 4))⁻¹ • ((q X ⊗ₖ q X) *ᵥ outer (shift X) E))

private theorem field_failure (X : V) (hq : (q X).PosDef) (hN : 0 < N X)
    (hs : ¬SmallShift X) (E : Fin 3 → ℝ) :
    fieldBlock X E (minimizingField X E) ≤ 0 := by
  let k := N X * vol X / 4
  have hv : 0 < vol X := Real.sqrt_pos.mpr hq.det_pos
  have hk : 0 < k := by unfold k; positivity
  have hi := nonsing_inv_mul (q X) (isUnit_iff_ne_zero.mpr hq.det_pos.ne')
  have hK : ((q X)⁻¹ ⊗ₖ (q X)⁻¹) * (q X ⊗ₖ q X) = 1 := by
    rw [← mul_kronecker_mul, hi, one_kronecker_one]
  have h := complete _ _ (hq.inv.kronecker hq.inv) hK (outer (shift X) E) (minimizingField X E) k
  have hz : (2*k) • minimizingField X E + (q X ⊗ₖ q X) *ᵥ outer (shift X) E = 0 := by
    change (2*k) • (-((2*k)⁻¹ • ((q X ⊗ₖ q X) *ᵥ outer (shift X) E))) + _ = 0
    rw [smul_neg, smul_inv_smul₀ (by positivity), neg_add_cancel]
  rw [hz, zero_dotProduct, tensor_eval] at h
  have hg : 4*k*(N X / (2 * vol X)) = N X^2 / 2 := by
    unfold k
    field_simp
  have he : 4*k*fieldBlock X E (minimizingField X E) =
      (N X^2 / 2 - shift X ⬝ᵥ (q X *ᵥ shift X)) * (E ⬝ᵥ (q X *ᵥ E)) := by
    unfold fieldBlock
    rw [mul_add, mul_add, ← mul_assoc (4*k) (N X / _), hg]
    change N X^2 / 2 * _ + 4*k * (k * _) + _ = _
    linarith only [h]
  have hn : N X ^ 2 / 2 - shift X ⬝ᵥ (q X *ᵥ shift X) ≤ 0 := by
    unfold SmallShift at hs
    linarith only [not_lt.mp hs]
  apply nonpos_of_mul_nonpos_right _ (show 0 < 4*k by positivity)
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg hn (form_nonneg hq E)

/-- Sharpness concerns independent ordered tensor entries. The trial field
need not be antisymmetric or the curl of a canonical potential. -/
theorem principal_threshold (e μ : ℝ) (j : Jet) (hq : (q j.2.1.1).PosDef)
    (hN : 0 < N j.2.1.1) :
    (∀ w : Jet, High w → w ≠ 0 → 0 < mat e μ (0,j.2.1,w.2.2)) ↔ SmallShift j.2.1.1 := by
  refine ⟨?_, fun hs w => principal_positive e μ j w hq hN hs⟩
  intro hall
  by_contra hs
  let X := j.2.1.1
  let E : Fin 3 → ℝ := fun _ => 1
  let b := minimizingField X E
  let s : MatterLift.Signed := ((0,E),(0,0),fun i k => b (i,k))
  let w : Jet := (0,0,(0,0),s,0)
  have hw : w ≠ 0 := by
    intro he
    have hh := congrArg (fun z : Jet => z.2.2.2.1.1.2 0) he
    exact one_ne_zero (show (1:ℝ) = 0 from hh)
  have hpositive := hall w ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ hw
  change 0 < (oriented X e μ 0 s + MatterLift.orientedEnergy e μ (-0)
    (q X) (Physical.inv X) (vol X) (N X) (shift X) 0 0 0) / 2 at hpositive
  rw [neg_zero] at hpositive
  change 0 < (oriented X e μ 0 s + oriented X e μ 0 0) / 2 at hpositive
  rw [oriented_eq X e μ 0 s rfl, oriented_eq X e μ 0 0 rfl] at hpositive
  have hzero : scalarBlock X 0 0 = 0 := by simp [scalarBlock]
  have hezero : fieldBlock X 0 0 = 0 := by simp [fieldBlock]
  change 0 < (fieldBlock X E b + scalarBlock X 0 0 + scalarBlock X 0 0 +
    (fieldBlock X 0 0 + scalarBlock X 0 0 + scalarBlock X 0 0)) / 2 at hpositive
  rw [hezero, hzero] at hpositive
  have hbad : fieldBlock X E b ≤ 0 := field_failure X hq hN hs E
  linarith only [hpositive, hbad]

end EMKG.Full
#print axioms EMKG.Full.principal_positive
#print axioms EMKG.Full.principal_threshold
