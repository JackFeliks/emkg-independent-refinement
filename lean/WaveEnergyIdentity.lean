import WaveEnergyCalc

/-! Exact local balance with both the shift transport and spatial wave fluxes. -/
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


theorem flux_div (hf : RegularFields f) (hp : PeriodicFields f) (hu : Test u)
    (i : Axis) (z : SpaceTime) :
    dx (fun p => flux f p (fun j => dx u j p) i) i z =
      (∑ j, dx (cone f i j) i z * dx u j z) + ∑ j, cone f i j z * dx (dx u j) i z := by
  let L := fun j p => cone f i j p * dx u j p
  have P (j) : ContDiff ℝ ∞ (L j) := (cone_test hf hp i j).left.mul (smooth_dx hu.left j)
  change dx (fun p => ∑ j, L j p) i z = _
  rw [Cov.xsum L P,← sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    product_dx (cone_test hf hp i j).left (smooth_dx hu.left j) i z

theorem dx_double (hu : Test u) (i : Axis) (z : SpaceTime) :
    dx (fun p => 2 * u p) i z = 2 * dx u i z := by
  simp only [two_mul,sum_dx hu.left hu.left]

theorem dx_current (hf : RegularFields f) (hp : PeriodicFields f) (hu : Test u)
    (i : Axis) (z : SpaceTime) :
    dx (curr f u i) i z =
      2 * (flux f z (fun j => dx u j z) i * dx (adv f u) i z) +
      (2 * adv f u z) * (∑ j, dx (cone f i j) i z * dx u j z) +
      (2 * adv f u z) * (∑ j, cone f i j z * dx (dx u j) i z) +
      dx (beta f i) i z * energy f u z + beta f i z * dx (energy f u) i z := by
  have hv := adv_test hf hp hu
  have hL := flux_test hf hp hu i
  have hE := energy_test hf hp hu
  have hB := beta_test hf hp i
  unfold curr
  rw [sum_dx ((Linked.const 2).mul (hv.mul hL)).left (hB.mul hE).left,
    dx_double (hv.mul hL),product_dx hv.left hL.left,
    product_dx hB.left hE.left,flux_div hf hp hu]
  ring

theorem div_current (hf : RegularFields f) (hp : PeriodicFields f) (hu : Test u)
    (z : SpaceTime) :
    (∑ i, dx (curr f u i) i z) =
      2 * (∑ i, flux f z (fun j => dx u j z) i * dx (adv f u) i z) +
      (2 * adv f u z) * (∑ i, ∑ j, dx (cone f i j) i z * dx u j z) +
      (2 * adv f u z) * lap f u z +
      (∑ i, dx (beta f i) i z) * energy f u z + ∑ i, beta f i z * dx (energy f u) i z := by
  simp only [dx_current hf hp hu,lap,sum_add_distrib,mul_sum,sum_mul]

theorem balance (hf : RegularFields f) (hp : PeriodicFields f) (hu : Test u)
    (z : SpaceTime) :
    dt (energy f u) z - (∑ i, dx (curr f u i) i z) =
      lower f z (state f u z) + 2 * adv f u z * wave f u z := by
  have H : dt (energy f u) z =
      adv f (energy f u) z + ∑ i, beta f i z * dx (energy f u) i z :=
    sub_add_cancel _ _ |>.symm
  rw [H,adv_energy hf hp hu,div_current hf hp hu]
  simp only [wave,lower,energy,state]
  ring

#print axioms balance
end WaveEnergy
end EMKG.Full.Geometry.Charged.Jets.ADM
