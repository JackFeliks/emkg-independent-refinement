import BandSynthesis
import PhysicalTangentClosure
import PhysicalTangentRegular
import PhysicalInitialization

/-! The canonical projection is a single linear map on the ambient space
of all spatial slices. Its values on the image of smooth compatible states
are fixed by the Fourier integrals. The extension off this image is algebraic,
with no continuity or physical interpretation claimed there. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory Full Full.CoupledSymbol Full.GravityEquation
  Full.PositiveStep Physical
open TimeRef
open scoped ContDiff
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

def smoothStates : Submodule ℝ (Spatial → State) where
  carrier := {u | ContDiff ℝ ∞ u ∧ Compatible (freeze u)}
  zero_mem' := ⟨contDiff_const,compatible_zero⟩
  add_mem' := fun {u v} hu hv =>
    ⟨hu.1.add hv.1,compatible_add u v hu.1 hv.1 hu.2 hv.2⟩
  smul_mem' := fun r u hu =>
    ⟨contDiff_const.smul hu.1,compatible_smul r u hu.1 hu.2⟩

def takeCanonical : smoothStates →ₗ[ℝ] (Spatial → CanonicalPoint) where
  toFun u x := canonical (u.val x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem takeCanonical_injective : Function.Injective takeCanonical := by
  intro u v e
  have he : fields (freeze u.val) = fields (freeze v.val) :=
    congrArg (fun w : Spatial → CanonicalPoint => asFields (fun z => w z.2)) e
  have eq := congrArg state he
  rw [state_fields _ u.property.2,state_fields _ v.property.2] at eq
  exact Subtype.ext (funext fun x => congrFun eq (0,x))

def liftCanonical : (Spatial → CanonicalPoint) →ₗ[ℝ] smoothStates :=
  (takeCanonical.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr takeCanonical_injective)).choose

theorem liftCanonical_eq (u : smoothStates) : liftCanonical (takeCanonical u) = u :=
  DFunLike.congr_fun (takeCanonical.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr takeCanonical_injective)).choose_spec u

def projectSmooth (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ) :
    smoothStates →ₗ[ℝ] SpaceN α n where
  toFun u := projectReal b n p u.val
  map_add' := by
    intro u v
    refine PiLp.ext fun k => PiLp.ext fun i => ?_
    have a (s : smoothStates) : Continuous (fun x => b.coord i (s.val x)) :=
      (b.coord i).continuous_of_finiteDimensional.comp s.property.1.continuous
    simp only [projectReal,PiLp.toLp_apply,PiLp.add_apply,Submodule.coe_add,Pi.add_apply,
      map_add,sourceCoeff_add (a u) (a v),mul_add]
  map_smul' := by
    intro c u
    refine PiLp.ext fun k => PiLp.ext fun i => ?_
    simp only [projectReal,PiLp.toLp_apply,PiLp.smul_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply,Complex.real_smul]
    rw [sourceCoeff_mul c (fun x => b.coord i (u.val x)),mul_left_comm]

def canonicalProject (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ) :
    (Spatial → CanonicalPoint) →ₗ[ℝ] SpaceN α n :=
  (projectSmooth b n p).comp liftCanonical

theorem canonicalProject_state (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (u : Spatial → State) (hu : ContDiff ℝ ∞ u) (cu : Compatible (freeze u)) :
    canonicalProject b n p (fun x => canonical (u x)) = projectReal b n p u := by
  let v : smoothStates := ⟨u,hu,cu⟩
  change projectSmooth b n p (liftCanonical (takeCanonical v)) = _
  rw [liftCanonical_eq]
  rfl

theorem canonicalProject_slice (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (f : Fields) (hf : RegularFields f) (t : ℝ) :
    canonicalProject b n p (canonicalSlice f t) =
      projectReal b n p (fun x => state f (t,x)) := by
  have h : canonicalSlice f t = (fun x => canonical (state f (t,x))) := by
    funext x
    simp only [canonical,state,unpack_pack]
    rfl
  rw [h]
  exact canonicalProject_state b n p _ (slice_smooth f hf t) (slice_compatible f hf t)

#print axioms takeCanonical_injective
#print axioms canonicalProject_state
#print axioms canonicalProject_slice
end EMKG.Uniform.Torus.Family
