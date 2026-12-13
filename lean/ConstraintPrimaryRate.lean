import ConstraintPrimaryFlux

/-! On a Euclidean slice the lapse and shift momenta are sourced by
the geometric constraints, including the divergence of the gravitational
flux. The conversion uses the inverse ADM Legendre map. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace Primary
variable {f : Fields} {κ e μ : ℝ}

private theorem connection (h : Slice f) : spatialLeviCivita f.X = 0 := by
  funext k i j z
  simp [spatialLeviCivita,h.flat,spatialD]

private theorem mixed (κ : ℝ) (h : Slice f) (z : SpaceTime) :
    admK κ f z - (admK κ f z).trace • (1 : Mat) = κ • q (f.P z) := by
  let Q := q (f.P z)
  have E : admK κ f z = κ • (Q - (Q.trace/2) • (1:Mat)) := by
    simp [admK,Q,h.flat,h.volume]
  have T : (admK κ f z).trace = -(κ * Q.trace/2) := by
    rw [E,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
    simp only [Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul]
    ring
  rw [T,E,smul_sub,smul_smul,neg_smul,sub_neg_eq_add,← mul_div_assoc,sub_add_cancel]

private theorem moment (hκ : κ ≠ 0) (h : Slice f) (z : SpaceTime) :
    q (f.P z) = admPi κ (f.X z) (admK κ f z) := by
  simp only [admPi,h.volume,h.flat,show (1:Mat)⁻¹ = 1 by simp,shape,Matrix.one_mul,
    Matrix.mul_one,mixed κ h,smul_smul,one_div,inv_mul_cancel₀ hκ,one_smul]

private theorem scalar_source (hκ : κ ≠ 0) (hf : RegularFields f) (h : Slice f)
    (e μ : ℝ) (z : SpaceTime) :
    hamC κ e μ f z = -κ * (kinetic κ (f.X z) (f.P z) + normalMatterEnergy e μ f z) := by
  have K := kinetic_admPi κ _ _ _ hκ (hf.det z) (moment hκ h z)
  have S : spatialScalar f.X z = 0 := by
    simp [spatialScalar,connection h,spatialRicci,ricciProduct,spatialD,Pi.zero_def]
  rw [hamC,scalarConstraint,S,K,h.lapse,h.volume]
  field_simp
  ring

private def pick (i : Axis) (k : Fin 10) : OJet →L[ℝ] ℝ := bounded {
  toFun := fun g => g.1.2.2.1 i k
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
}

private theorem extract {g : SpaceTime → OJet} (hg : ContDiff ℝ ∞ g)
    (i : Axis) (k : Fin 10) (z : SpaceTime) :
    (spatialD g z i).1.2.2.1 i k = spatialD (fun w => (g w).1.2.2.1 i k) z i := by
  have H := (pick i k).hasFDerivAt.comp z ((hg.differentiable (by simp) z).hasFDerivAt)
  exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (direction i)) H.fderiv.symm

private theorem eval_sum (Y : Axis → V) (k : Fin 10) : (∑ i, Y i) k = ∑ i, Y i k :=
  map_sum (EuclideanSpace.proj k : V →L[ℝ] ℝ) Y Finset.univ

private theorem lapse_div (κ e μ : ℝ) (hf : RegularFields f) (h : Slice f) (z : SpaceTime) :
    N (∑ i, (spatialD (continuumFlux κ e μ f) z i).1.2.2.1 i) = 0 := by
  let g := continuumFlux κ e μ f
  have H (i : Axis) : N ((spatialD g z i).1.2.2.1 i) = 0 := by
    have X : (fun w => g w |>.1.2.2.1 i 6) = fun _ => (0:ℝ) :=
      funext fun w => (flux_value κ e μ hf h w).2.2.1 i
    unfold N
    rw [extract (continuumFlux_smooth κ e μ _ hf) i 6 z,X]
    simp [spatialD]
  simpa only [N,eval_sum] using (Finset.sum_eq_zero (s:=Finset.univ)
    (f:=fun i => N ((spatialD g z i).1.2.2.1 i)) (fun i _ => H i))

private theorem shift_div (κ e μ : ℝ) (hf : RegularFields f) (h : Slice f)
    (z : SpaceTime) (j : Axis) :
    GaugeExample.vacuumMomentum f.X (admK κ f) j z =
      κ/2 * shift (∑ i, (spatialD (continuumFlux κ e μ f) z i).1.2.2.1 i) j := by
  let g := continuumFlux κ e μ f
  have H (i : Axis) : spatialD (fun w => (κ • q (f.P w)) i j) z i =
      κ/2 * shift ((spatialD g z i).1.2.2.1 i) j := by
    let a := (⟨j.val+7,by omega⟩ : Fin 10)
    let L := (κ/2) • pick i a
    have E : (fun w => (κ • q (f.P w)) i j) = L ∘ g := by
      funext w
      change κ * q (f.P w) i j = κ/2 * shift ((g w).1.2.2.1 i) j
      rw [show shift ((g w).1.2.2.1 i) j = _ from (flux_value κ e μ hf h w).2.2.2 i j]
      ring
    rw [E]
    have D := L.hasFDerivAt.comp z
      (((continuumFlux_smooth κ e μ _ hf).differentiable (by simp) z).hasFDerivAt)
    exact congrArg (fun F : SpaceTime →L[ℝ] ℝ => F (direction i)) D.fderiv
  simp only [GaugeExample.vacuumMomentum,connection h,Pi.zero_apply,zero_mul,sub_self,
    Finset.sum_const_zero,add_zero,h.flat,show (1:Mat)⁻¹ = 1 by simp,Matrix.one_mul,mixed κ h,H]
  simp only [shift,eval_sum,Finset.mul_sum]
  rfl

theorem flat_primary_rate (hκ : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (h : Slice f)
    (z : SpaceTime) :
    let R := (flow κ e μ f z).1.2
    κ * N R = hamC κ e μ f z ∧ ∀ j, κ/2 * shift R j = momC κ e f j z := by
  let g := continuumFlux κ e μ f
  let Y := ∑ i, (spatialD g z i).1.2.2.1 i
  have L := flux_value κ e μ hf h z
  constructor
  · change κ * -(N (g z).1.1 - N Y) = _
    rw [scalar_source hκ hf h,L.1,show N Y = 0 from lapse_div κ e μ hf h z]
    ring
  · intro j
    change κ/2 * -(shift (g z).1.1 j - shift Y j) = _
    rw [momC,shift_div κ e μ hf h z j,L.2.1]
    unfold Y g
    ring

#print axioms flat_primary_rate
end Primary
end EMKG.Full.Geometry.Charged.Jets
