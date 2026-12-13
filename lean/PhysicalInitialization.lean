import BandState
import GravityEquationPeriodic

/-! Any regular physical field gives compatible spatial initial data at
each time, including the curl component of the Maxwell field. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Full Full.CoupledSymbol Full.GravityEquation
open scoped Real ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem slice_smooth (f : Fields) (hf : RegularFields f) (t : ℝ) :
    ContDiff ℝ ∞ (fun x : Spatial => state f (t,x)) := by
  have g : ContDiff ℝ ∞ (fun x : Spatial => (t,x)) := contDiff_const.prodMk contDiff_id
  exact GravityEquation.extract.contDiff.comp ((MatterSymbol.jet_regular f hf).comp g)

theorem slice_wrap (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (t : ℝ) :
    ∀ x y, wrap x = wrap y → state f (t,x) = state f (t,y) := by
  intro x y he
  apply state_periodic f hf pf t x y
  intro j
  have hz : (((x j / (2*π) - y j / (2*π) : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrFun he j)
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  rw [zsmul_eq_mul,mul_one,← sub_div] at hk
  exact ⟨k,by linarith [(div_eq_iff (show (2:ℝ)*π ≠ 0 by positivity)).mp hk.symm]⟩

theorem slice_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SpaceTime → E) (hg : ContDiff ℝ ∞ g) (t : ℝ) (z : SpaceTime) (i : Fin 3) :
    spatialD (fun w : SpaceTime => g (t,w.2)) z i = spatialD g (t,z.2) i := by
  let L : SpaceTime →L[ℝ] Spatial := ContinuousLinearMap.snd ℝ ℝ Spatial
  have h := (hasFDerivAt_const (𝕜:=ℝ) t z).prodMk L.hasFDerivAt
  have hd := ((hg.differentiable (by simp) (t,z.2)).hasFDerivAt.comp z h).fderiv
  have applied := congrArg (fun A : SpaceTime →L[ℝ] E => A (direction i)) hd
  exact applied

theorem slice_compatible_of_smooth (u : SpaceTime → State) (hu : ContDiff ℝ ∞ u)
    (cu : Compatible u) (t : ℝ) :
    Compatible (freeze (fun x : Spatial => u (t,x))) := by
  have h := unpack.contDiff.comp hu.fst
  have hx : ContDiff ℝ ∞ (fields u).X := h.fst
  have hs : ContDiff ℝ ∞ (fields u).φ := h.snd
  have ha (j) : ContDiff ℝ ∞ ((fields u).A j) := contDiff_pi.mp hu.snd.snd.fst j
  constructor
  · intro z
    exact (cu.gravity (t,z.2)).trans (funext (slice_direction _ hx t z)).symm
  · intro z
    exact (cu.scalar (t,z.2)).trans (funext (slice_direction _ hs t z)).symm
  · intro z
    have da (i j) := (slice_direction _ (ha j) t z i).symm
    have de (i j) := congrArg₂ (· - ·) (da i j) (da j i)
    refine (cu.curl (t,z.2)).trans ?_
    funext j
    fin_cases j
    · exact de 1 2
    · exact de 2 0
    · exact de 0 1

theorem slice_compatible (f : Fields) (hf : RegularFields f) (t : ℝ) :
    Compatible (freeze (fun x : Spatial => state f (t,x))) := by
  exact slice_compatible_of_smooth (state f)
    (GravityEquation.extract.contDiff.comp (MatterSymbol.jet_regular f hf)) (compatible_state f) t

#print axioms slice_smooth
#print axioms slice_wrap
#print axioms slice_direction
#print axioms slice_compatible_of_smooth
#print axioms slice_compatible
end EMKG.Uniform.Torus.Family
