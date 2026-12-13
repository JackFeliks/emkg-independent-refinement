import FluxMain
import AreaProfile
import OuterResidual
import FourPoly

/-! No evolution assumptions. One common residual bound over every compatible
state of the two band neighborhoods, simultaneously over all cutoffs. -/
noncomputable section
namespace EMKG.Full.Length
open Set
open scoped ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

open EMKG.Uniform.Torus Family
open CoupledSymbol (State)
open GravityEquation (fields Compatible rebuild)
open PositiveStep (ResidualBound)
variable {α : Type} [Fintype α]

theorem stage_length (b : Module.Basis α ℝ State) (s : ℕ) (ord : 4 ≤ s)
    (κ e μ T : ℝ) {D W : Sets α} {C : ℝ}
    (d : Family.Domain D b (s+2) C) (kw : CompactRange W b (s+1)) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (m : ℕ) (w : SpaceN α m), w ∈ derivativeSpace b m →
      w ∈ D m → weaken α m w ∈ W m →
      ResidualBound κ e μ T P (fields (freeze (poly b (s+2) w))) := by
  let ι := Σ m : ℕ, {w : SpaceN α m //
    w ∈ derivativeSpace b m ∧ w ∈ D m ∧ weaken α m w ∈ W m}
  let u := fun a : ι => poly b (s+2) a.2.val
  have hu : UC 4 u := poly_uc b s ord (fun a : ι => a.1) (fun a => a.2.val)
    d.B d.pos (fun a => d.bounded _ _ a.2.property.2.1)
  have jet (a : ι) (x : Spatial) : rebuild (u a x) ∈ kw.K :=
    kw.trial_mem a.2.property.2.2 x
  have co (a : ι) : Compatible (freeze (u a)) := (mem_input (s+2) a.2.property.1).2
  let g (a : ι) := fields (freeze (u a))
  have hf (a : ι) : RegularFields (g a) := frozen_fields_regular _ (hu.smooth a)
    (fun x => kw.pos _ (jet a x)) (fun x => kw.lapse _ (jet a x))
  let X := fun j : OJet => j.1.1
  have kc := kw.compact.image (show Continuous X from continuous_fst.fst)
  have flux : UC 4 (fun a => physicalFlux κ e μ (g a)) := by
    refine flux_uc κ e μ g (profile_uc u hu co hf) _ kc ?_ ?_ ?_
    · rintro _ ⟨j,hj,rfl⟩
      exact (kw.pos _ hj).det_pos
    · rintro _ ⟨j,hj,rfl⟩
      exact kw.lapse _ hj
    · exact fun a z => ⟨_,jet a z.2,rfl⟩
  obtain ⟨P,hP,h⟩ := residual_of_flux κ e μ T g hf flux
  exact ⟨P,hP,fun m w hw hd hv => h ⟨m,w,hw,hd,hv⟩⟩

#print axioms stage_length
end EMKG.Full.Length
