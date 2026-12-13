import EMKGLimit
import PoissonBound

/-! The two-field mean correction and the electric correction in the actual
phase space. The scalar increments are constant, so their differences
vanish. A translated electric array has the same total square as the original. -/
noncomputable section
namespace EMKG.Full
open Repair.Midpoint Repair.Midpoint.Gauge
open Repair.Projection (changeP changePhi divE)
open Repair.PoissonBound (power)
open Finset
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000

variable {n : ℕ}

def adjustedPhase (y : Phase (Grid n)) (σ t : ℝ) (W : Axis → Grid n → ℝ) :
    Phase (Grid n) :=
  (y.1, (y.2.1.1,fun x => changePhi (y.2.1.2 x) (1,0) σ t),
    (y.2.2.1 + W,fun x => changeP (y.2.2.2 x) (1,0) t))

theorem sample_density (e : ℝ) (y : Phase (Grid n)) (x : Grid n) :
    Repair.Midpoint.Gauge.density (moves n) (spacing n) e y.2 x =
      divE (Repair.Projection.axis (n+1)) (spacing n) y.2.2.1 x +
      e * Repair.Projection.charge (y.2.2.2 x) (y.2.1.2 x) := by
  have shift (i : Axis) : (moves n i).symm x = x - Repair.Projection.axis (n+1) i := by
    have a : Repair.ProductWords.axis (n+1) i = Repair.Projection.axis (n+1) i := by
      funext j
      by_cases h : j = i <;> simp [Repair.ProductWords.axis, Repair.Projection.axis, h]
    apply (moves n i).injective
    rw [Equiv.apply_symm_apply]
    change x = x - Repair.Projection.axis (n+1) i + Repair.ProductWords.axis (n+1) i
    rw [a, sub_add_cancel]
  change (∑ i, (y.2.2.1 i x - y.2.2.1 i ((moves n i).symm x)) / spacing n) +
    e * charge (y.2.2.2 x) (y.2.1.2 x) = _
  simp only [shift, divE, charge, Repair.Projection.charge]
  ring

theorem adjusted_density (e : ℝ) (y : Phase (Grid n)) (σ t : ℝ)
    (W : Axis → Grid n → ℝ) (x : Grid n) :
    Repair.Midpoint.Gauge.density (moves n) (spacing n) e (adjustedPhase y σ t W).2 x =
      divE (Repair.Projection.axis (n+1)) (spacing n) (y.2.2.1 + W) x +
      e * Repair.Projection.charge (changeP (y.2.2.2 x) (1,0) t)
        (changePhi (y.2.1.2 x) (1,0) σ t) :=
  sample_density e (adjustedPhase y σ t W) x

private theorem adjusted_difference (y : Phase (Grid n)) (σ t : ℝ)
    (W : Axis → Grid n → ℝ) :
    adjustedPhase y σ t W - y =
      (0, (0,fun _ => (σ*t,0)), (W,fun _ => (0,t))) := by
  refine Prod.ext (sub_self y.1) (Prod.ext (Prod.ext (sub_self y.2.1.1) ?_) (Prod.ext ?_ ?_))
  · funext x
    ext <;> simp [adjustedPhase, changePhi]
  · exact add_sub_cancel_left y.2.2.1 W
  · funext x
    ext <;> simp [adjustedPhase, changeP]

private theorem signed_correction (W : Axis → Grid n → ℝ) (u p : Plane)
    (b : Bool) (x : Grid n) (K : ℝ) (hu : ‖u‖ ≤ K)
    (hw : ∀ i, |edge (moves n) b W i x| ≤ K) :
    ‖MatterLift.signed (moves n) (spacing n) b x ((0,fun _ => u),W,fun _ => p)‖ ≤ K := by
  have hk := (norm_nonneg u).trans hu
  unfold MatterLift.signed
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,?_⟩⟩
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    simpa [edge] using hk
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact hw i
  · exact (pi_norm_le_iff_of_nonempty _).mpr (fun _ => hu)
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    simpa using hk
  · apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro j
    simpa [rawCurl, edge] using hk

private theorem local_correction (y : Phase (Grid n)) (σ t : ℝ)
    (W : Axis → Grid n → ℝ) (hs : σ^2 = 1) (x : Grid n) :
    ‖J (moves n) (spacing n) x (adjustedPhase y σ t W - y)‖^2 ≤
      t^2 + (∑ i, W i x ^ 2) + ∑ i, W i ((moves n i).symm x) ^ 2 := by
  let A := ∑ i, W i x ^ 2
  let B := ∑ i, W i ((moves n i).symm x) ^ 2
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  let K := Real.sqrt (t^2 + A + B)
  have hk : 0 ≤ K := Real.sqrt_nonneg _
  have hk2 : K^2 = t^2 + A + B := Real.sq_sqrt (by positivity)
  have ht : |t| ≤ K := le_of_sq_le_sq (by rw [sq_abs,hk2]; linarith) hk
  have hu : ‖(σ*t,(0:ℝ))‖ ≤ K := by
    refine norm_prod_le_iff.mpr ⟨?_, by rwa [norm_zero]⟩
    rw [Real.norm_eq_abs]
    exact le_of_sq_le_sq (by rw [sq_abs,mul_pow,hs,hk2]; linarith) hk
  have hp : ‖((0:ℝ),t)‖ ≤ K := norm_prod_le_iff.mpr
    ⟨by rwa [norm_zero], by rwa [Real.norm_eq_abs]⟩
  have hw (b : Bool) (i : Axis) : |edge (moves n) b W i x| ≤ K := by
    apply le_of_sq_le_sq _ hk
    rw [sq_abs,hk2]
    cases b
    · have h : W i ((moves n i).symm x) ^ 2 ≤ B :=
        single_le_sum (f := fun j => W j ((moves n j).symm x)^2)
          (fun _ _ => sq_nonneg _) (mem_univ i)
      exact h.trans (le_add_of_nonneg_left (by positivity))
    · have h : W i x ^ 2 ≤ A :=
        single_le_sum (f := fun j => W j x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      exact h.trans (by linarith [sq_nonneg t])
  rw [adjusted_difference]
  refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans hk2.le
  change ‖((0:ℝ), observeG (moves n) (spacing n) x 0,
    MatterLift.extract (moves n) (spacing n) x ((0,fun _ => (σ*t,0)),W,fun _ => (0,t)))‖ ≤ K
  rw [map_zero]
  exact norm_prod_le_iff.mpr ⟨by rwa [norm_zero], norm_prod_le_iff.mpr
    ⟨by rwa [norm_zero], norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨hu,hp⟩,
      norm_prod_le_iff.mpr ⟨signed_correction W _ _ true x K hu (hw true),
        signed_correction W _ _ false x K hu (hw false)⟩⟩⟩⟩

theorem adjusted_defect (y : Phase (Grid n)) (σ t : ℝ) (W : Axis → Grid n → ℝ)
    (hs : σ^2 = 1) :
    defectSq (moves n) (spacing n) (adjustedPhase y σ t W - y) ≤
      (Fintype.card (Grid n) : ℝ) * t^2 + 2 * ∑ i, power (W i) := by
  have pos : (∑ x, ∑ i, W i x ^ 2) = ∑ i, power (W i) := sum_comm
  have neg : (∑ x, ∑ i, W i ((moves n i).symm x) ^ 2) = ∑ i, power (W i) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => Equiv.sum_comp (moves n i).symm (fun x => W i x ^ 2)
  refine (sum_le_sum (s := univ) (fun x _ => local_correction y σ t W hs x)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, pos, neg]
  linarith

#print axioms sample_density
#print axioms adjusted_density
#print axioms adjusted_defect
end EMKG.Full
