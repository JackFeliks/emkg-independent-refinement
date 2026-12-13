import WaveEnergyForm
import WaveCombineCalc

/-! The derivative of the anisotropic gradient form in the moving frame. -/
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


def gradForm (f : Fields) (G : Axis → Scalar) : Scalar :=
  fun z => ∑ i, ∑ j, G i z * cone f i j z * G j z

theorem grad_test (hf : RegularFields f) (hp : PeriodicFields f)
    {G : Axis → Scalar} (hg : ∀ i, Test (G i)) : Test (gradForm f G) :=
  Linked.sum fun i => Linked.sum fun j => ((hg i).mul (cone_test hf hp i j)).mul (hg j)

theorem flux_test (hf : RegularFields f) (hp : PeriodicFields f) (hu : Test u) (i : Axis) :
    Test (fun z => flux f z (fun j => dx u j z) i) :=
  Linked.sum fun j => (cone_test hf hp i j).mul (hu.spatial j)

theorem energy_test (hf : RegularFields f) (hp : PeriodicFields f) (hu : Test u) :
    Test (energy f u) :=
  (hu.sq.add (adv_test hf hp hu).sq).add (grad_test hf hp (G:=dx u) hu.spatial)

theorem curr_test (hf : RegularFields f) (hp : PeriodicFields f) (hu : Test u) (i : Axis) :
    Test (curr f u i) :=
  ((Linked.const 2).mul ((adv_test hf hp hu).mul (flux_test hf hp hu i))).add
    ((beta_test hf hp i).mul (energy_test hf hp hu))

theorem adv_sq (f : Fields) (hu : Test u) (z : SpaceTime) :
    adv f (fun p => u p ^ 2) z = 2*u z*adv f u z := by
  simp only [sq,WCalc.mul f hu.left hu.left]
  ring

theorem adv_grad (hf : RegularFields f) (hp : PeriodicFields f)
    {G : Axis → Scalar} (hg : ∀ i, Test (G i)) (z : SpaceTime) :
    adv f (gradForm f G) z =
      2 * (∑ i, flux f z (fun j => G j z) i * adv f (G i) z) +
      (∑ i, ∑ j, G i z * adv f (cone f i j) z * G j z) := by
  let L := fun i j p => G i p * cone f i j p * G j p
  have U (i j) : ContDiff ℝ ∞ (L i j) :=
    ((hg i).left.mul (cone_test hf hp i j).left).mul (hg j).left
  let R (i j) := cone f i j z * G j z * adv f (G i) z
  have D (i j) : adv f (L i j) z = R i j + R j i +
      G i z * adv f (cone f i j) z * G j z := by
    unfold L R
    rw [WCalc.mul f ((hg i).left.mul (cone_test hf hp i j).left) (hg j).left,
      WCalc.mul f (hg i).left (cone_test hf hp i j).left,cone_symm f j i]
    ring
  change adv f (fun p => ∑ i, ∑ j, L i j p) z = _
  rw [WCalc.sum f _ (fun i => ContDiff.sum (s:=univ) fun j _ => U i j)]
  have Y : (∑ i, adv f (fun p => ∑ j, L i j p) z) =
      ∑ i, ∑ j, (R i j + R j i + G i z * adv f (cone f i j) z * G j z) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WCalc.sum f (L i) (U i)]
    exact Finset.sum_congr rfl fun j _ => D i j
  change (∑ i, adv f (fun p => ∑ j, L i j p) z) = _
  rw [Y]
  simp only [sum_add_distrib]
  have F : (∑ i, flux f z (fun j => G j z) i * adv f (G i) z) =
      (∑ i, ∑ j, R i j) := by simp only [flux,sum_mul,R]
  rw [F,sum_comm (f:=fun i j => R j i)]
  ring

theorem adv_energy (hf : RegularFields f) (hp : PeriodicFields f) (hu : Test u)
    (z : SpaceTime) :
    adv f (energy f u) z =
      2*u z*adv f u z + 2*adv f u z*adv f (adv f u) z +
      2 * (∑ i, flux f z (fun j => dx u j z) i * dx (adv f u) i z) +
      2 * (∑ i, flux f z (fun j => dx u j z) i * strain f z (fun j => dx u j z) i) +
      (∑ i, ∑ j, dx u i z * adv f (cone f i j) z * dx u j z) := by
  have hv := adv_test hf hp hu
  change adv f (fun p => u p ^ 2 + adv f u p ^ 2 + gradForm f (dx u) p) z = _
  rw [WCalc.add f (hu.sq.left.add hv.sq.left) (grad_test hf hp (G:=dx u) hu.spatial).left,
    WCalc.add f hu.sq.left hv.sq.left,adv_sq f hu,adv_sq f hv,
    adv_grad hf hp (G:=dx u) hu.spatial]
  simp only [WCalc.comm hf hu.left,mul_add,sum_add_distrib,strain]
  ring

#print axioms adv_energy
end WaveEnergy
end EMKG.Full.Geometry.Charged.Jets.ADM
