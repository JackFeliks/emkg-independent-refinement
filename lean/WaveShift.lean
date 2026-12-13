import DirectLimit
import SymBase

/-! The Fourier shift estimate for all observations of a sampled phase.
The offset is arbitrary, so the same periodization applies to a whole
edge trace and to the midpoint evaluation of the electric field. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series
open Full.PositiveStep Full.Selector
open GravityEquation (canonical unpack)
open Repair.ProductWords (axis)
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

theorem sample_translate (n : ℕ) (d : Grid n) (u v : Spatial → CanonicalPoint)
    (eq : ∀ (x : Grid n) (a : Spatial), v (location n x + a) = u (location n (d+x) + a)) :
    sliceSampler n v = Selector.translate d (sliceSampler n u) := by
  have node (x : Grid n) : v (location n x) = u (location n (d+x)) := by
    simpa only [add_zero] using eq x 0
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · funext x
    have hv := congrArg (fun y : CanonicalPoint => y.1.1) (node x)
    exact hv
  · funext x
    have hv := congrArg (fun y : CanonicalPoint => y.1.2) (node x)
    exact hv
  · funext i x
    simp only [sliceSampler, Selector.translate, LinearMap.coe_mk, AddHom.coe_mk, fromSites, Algebra.site]
    congr 1
    funext θ
    exact congrArg (fun y : CanonicalPoint => y.2.1.1 i)
      (eq x ((θ*spacing n) • (direction i).2))
  · funext x
    have hv := congrArg (fun y : CanonicalPoint => y.2.1.2) (node x)
    exact hv
  · funext i x
    exact congrArg (fun y : CanonicalPoint => y.2.2.1 i)
      (eq x ((spacing n/2) • (direction i).2))
  · funext x
    have hv := congrArg (fun y : CanonicalPoint => y.2.2.2) (node x)
    exact hv

theorem shift_phase (b : Module.Basis α ℝ State) (s n : ℕ) {m : ℕ}
    (v w : SpaceN α m) (i : Axis)
    (eq : ∀ x, poly b s v x = poly b (s+1) w (x + (spacing n) • (direction i).2) -
      poly b (s+1) w x) :
    samplePoly b s n v = Selector.translate (axis (n+1) i) (samplePoly b (s+1) n w) -
      samplePoly b (s+1) n w := by
  let u := poly b (s+1) w
  have per := frozen_periodic u (poly_periodic b (s+1) w)
  rw [eq_sub_iff_add_eq,samplePoly_eq,samplePoly_eq,← map_add]
  apply sample_translate
  intro x a
  have pa : FieldPeriodic (fun z : SpaceTime => u (z.2 + a)) := by
    intro t y z hp
    apply per t (y+a) (z+a)
    intro j
    obtain ⟨k,hk⟩ := hp j
    refine ⟨k,?_⟩
    rw [Pi.add_apply, Pi.add_apply, hk, add_right_comm]
  have trans : u (location n x + a + (spacing n) • (direction i).2) =
      u (location n (axis (n+1) i + x) + a) := by
    rw [add_right_comm, add_comm (axis (n+1) i)]
    exact (signed_sites pa n 0 i x).1
  simp only [Pi.add_apply, Function.comp_apply, eq]
  change canonical (u _ - u _) + canonical (u _) = canonical (u _)
  rw [trans,canonical,canonical,canonical,Prod.fst_sub,map_sub]
  simp only [Prod.mk_add_mk,Prod.fst_sub,Prod.snd_sub,sub_add_cancel]

#print axioms shift_phase
end EMKG.Uniform.Torus.Family

namespace EMKG.Full.Selector
open Set Relative PositiveStep TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]
open Family

theorem band_edges (b : Module.Basis α ℝ State) (s : ℕ) (ord : 4 ≤ s)
    {D : Sets α} (d : Family.Domain D b (s+2) lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (w : SpaceN α m), w ∈ D m →
      ∀ i x, ‖J (moves n) (spacing n) (moves n i x) (samplePoly b (s+2) n w) -
        J (moves n) (spacing n) x (samplePoly b (s+2) n w)‖ ≤ C*spacing n := by
  have sc : 1 ≤ samplingScale := (Classical.choose_spec fourier_embedding).1
  have pos := d.pos
  refine ⟨2*(samplingScale*((2*‖realSample b‖)*d.B)),by positivity,?_⟩
  intro m n w hw i x
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  obtain ⟨v,hv,eq⟩ := shift_size b (s+1) w i (spacing n) hh
  have ob := sampler_estimate (show 4 ≤ s+1 by omega) (by positivity)
    (poly_fourier_size b (s+1) v) n x
  have size := hv.trans (mul_le_mul_of_nonneg_left (d.bounded m w hw) hh.le)
  let a := Repair.ProductWords.axis (n+1) i
  rw [show moves n i x = a+x from add_comm x a, ← translate_J, ← map_sub,
    ← shift_phase b (s+1) n v w i eq]
  refine ob.trans ?_
  rw [show 2*(samplingScale*((2*‖realSample b‖)*d.B))*spacing n =
    2*(samplingScale*((2*‖realSample b‖)*(spacing n*d.B))) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left size (by positivity)) (by positivity)) (by positivity)

#print axioms band_edges
end EMKG.Full.Selector
