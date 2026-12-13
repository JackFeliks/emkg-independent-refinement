import ConcreteTests

/-! The two real coefficients of the observed Fourier polynomial.
A fixed real linear map reads the cosine channel. Rotation of the
complex coefficient by i supplies the signed sine channel. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series
open Full.PositiveStep Set
open GravityEquation (canonical)
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α] {m : ℕ}

def canonicalProjection : State →ₗ[ℝ] CanonicalPoint where
  toFun := canonical
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def realSample (b : Module.Basis α ℝ State) : Fibre α →L[ℝ] CanonicalPoint :=
  Full.bounded {
    toFun := fun z => ∑ i, (z i).re • canonical (b i)
    map_add' := by
      intro z w
      simp only [PiLp.add_apply,Complex.add_re,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro c z
      simp only [PiLp.smul_apply,Complex.smul_re,Finset.smul_sum,smul_smul,
        smul_eq_mul,RingHom.id_apply] }

theorem harmonic_sample (b : Module.Basis α ℝ State) (d : Freq) (z : Fibre α) (x : Spatial) :
    harmonic d (realSample b z) (realSample b (rotation α z)) x =
      ∑ i, (phase x d * z i).re • canonical (b i) := by
  change Real.cos (argument d x) • (∑ i, (z i).re • canonical (b i)) +
    Real.sin (argument d x) • (∑ i, (rotation α z i).re • canonical (b i)) = _
  rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [phase,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,rotation_apply,Complex.I_re,Complex.I_im]
  module

theorem sample_series (b : Module.Basis α ℝ State) (s : ℕ)
    (w : SpaceN α m) (x : Spatial) :
    HasSum (fun d => harmonic d (realSample b (profile s w d))
      (realSample b (rotation α (profile s w d))) x) (canonical (poly b s w x)) := by
  refine ((mode_inj m).hasSum_iff ?_).mp ?_
  · intro d hd
    have e : profile s w d = 0 := by
      change (wt s d)⁻¹ • (extend (mode m) (Projection.J (mode m) (taper m) w) d) = 0
      rw [away _ _ hd,smul_zero]
    simp only [e,map_zero,PositiveStep.harmonic,smul_zero,add_zero]
  · change HasSum _ (canonicalProjection (poly b s w x))
    rw [poly_sum,map_sum]
    simp only [map_smul]
    simp only [Complex.re_sum,Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [Function.comp_def,harmonic_sample,profile_mode]
    exact hasSum_fintype _

#print axioms harmonic_sample
#print axioms sample_series
end EMKG.Uniform.Torus.Family
