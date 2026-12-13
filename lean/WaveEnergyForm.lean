import WaveRegular

/-! Quadratic forms for one component of the material wave equation.
The source is bounded only after summing over the four components. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Set Filter
open scoped Topology
namespace WaveEnergy
variable {f : Fields} {T : ℝ} {u v : Scalar}


abbrev Data := ℝ × ℝ × Spatial

def state (f : Fields) (u : Scalar) (z : SpaceTime) : Data :=
  (u z, adv f u z, fun i => dx u i z)

def form (f : Fields) (z : SpaceTime) (w : Data) : ℝ :=
  w.1^2 + w.2.1^2 + ∑ i, ∑ j, w.2.2 i * cone f i j z * w.2.2 j

def size (w : Data) : ℝ := w.1^2 + w.2.1^2 + ∑ i, w.2.2 i ^ 2

def flux (f : Fields) (z : SpaceTime) (G : Spatial) (i : Axis) : ℝ :=
  ∑ j, cone f i j z * G j

def strain (f : Fields) (z : SpaceTime) (G : Spatial) (i : Axis) : ℝ :=
  ∑ j, dx (beta f j) i z * G j

def lower (f : Fields) (z : SpaceTime) (w : Data) : ℝ :=
  2*w.1*w.2.1 +
  2 * (∑ i, flux f z w.2.2 i * strain f z w.2.2 i) +
  (∑ i, ∑ j, w.2.2 i * adv f (cone f i j) z * w.2.2 j) -
  2 * w.2.1 * (∑ i, ∑ j, dx (cone f i j) i z * w.2.2 j) -
  (∑ i, dx (beta f i) i z) * form f z w

def rate (f : Fields) (C : ℝ) (z : SpaceTime) (w : Data) : ℝ :=
  lower f z w + w.2.1^2 + (Fintype.card (Option Axis) : ℝ) * (C * size w)

def energy (f : Fields) (u : Scalar) : Scalar := fun z => form f z (state f u z)

def curr (f : Fields) (u : Scalar) (i : Axis) : Scalar := fun z =>
  2 * (adv f u z * flux f z (fun j => dx u j z) i) + beta f i z * energy f u z

theorem cone_symm (f : Fields) (i j : Axis) (z : SpaceTime) :
    cone f i j z = cone f j i z := by
  have E : ((q (f.X z))⁻¹).transpose = (q (f.X z))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,q_symmetric]
  exact congrArg ((lapse f z)^2 * ·) (congrFun (congrFun E j) i)

open Matrix in
theorem form_pos (hf : RegularFields f) {z : SpaceTime} (pd : (q (f.X z)).PosDef)
    (w : Data) (hw : w ≠ 0) : 0 < form f z w := by
  by_cases hg : w.2.2 = 0
  · simp only [form,hg,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    by_cases h : w.1 = 0
    · have hp : w.2.1 ≠ 0 := fun p => hw (Prod.ext h (Prod.ext p hg))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hp)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  let A := (lapse f z)^2 • (q (f.X z))⁻¹
  have AP : A.PosDef := pd.inv.smul (sq_pos_of_pos (hf.lapse z))
  apply add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
  change 0 < ∑ i, ∑ j, w.2.2 i * A i j * w.2.2 j
  have E : (∑ i, ∑ j, w.2.2 i * A i j * w.2.2 j) = w.2.2 ⬝ᵥ (A *ᵥ w.2.2) := by
    simp only [dotProduct,mulVec,Finset.mul_sum,mul_assoc]
  rw [E]
  simpa only [star_trivial] using AP.dotProduct_mulVec_pos hg

private theorem scale_quad (A : Axis → Axis → ℝ) (r : ℝ) (G : Spatial) :
    (∑ i, ∑ j, (r • G) i * A i j * (r • G) j) = r^2*(∑ i, ∑ j, G i * A i j * G j) := by
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem form_smul (f : Fields) (z : SpaceTime) (r : ℝ) (w : Data) :
    form f z (r • w) = r^2 * form f z w := by
  simp only [form,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    scale_quad (fun i j => cone f i j z) r w.2.2]
  ring

theorem size_smul (r : ℝ) (w : Data) : size (r • w) = r^2 * size w := by
  simp only [size,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  ring

theorem rate_smul (f : Fields) (C : ℝ) (z : SpaceTime) (r : ℝ) (w : Data) :
    rate f C z (r • w) = r^2 * rate f C z w := by
  have L (A : Axis → ℝ) : (∑ j, A j * (r • w.2.2) j) = r * ∑ j, A j * w.2.2 j := by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have M : (∑ i, flux f z (r • w.2.2) i * strain f z (r • w.2.2) i) =
      r^2 * ∑ i, flux f z w.2.2 i * strain f z w.2.2 i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold flux strain
    rw [L (fun j => cone f i j z),L (fun j => dx (beta f j) i z)]
    ring
  have N : (∑ i, ∑ j, dx (cone f i j) i z * (r • w.2.2) j) =
      r * ∑ i, ∑ j, dx (cone f i j) i z * w.2.2 j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => L (fun j => dx (cone f i j) i z)
  simp only [rate,lower,size_smul,form_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,M,N,
    scale_quad (fun i j => adv f (cone f i j) z) r w.2.2]
  ring

#print axioms form_pos
#print axioms rate_smul
end WaveEnergy
end EMKG.Full.Geometry.Charged.Jets.ADM
