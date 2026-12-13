import RegRefConfig
import RegRefDelta

/-! A common length bound for every translated and divided discrepancy.
Uniformity includes the physical spacing, the spatial direction and the
Fourier cutoff. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep
open scoped ContDiff
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {ι : Type}

def edgeOffset (n : ℕ) (i : Axis) : StagePoint :=
  (0,0,0,Pi.single i (spacing n))

def edgeProfile (R : StagePoint → CanonicalPoint) (n : ℕ) (i : Axis)
    (p : StagePoint) : CanonicalPoint :=
  (spacing n)⁻¹ • (R (p + edgeOffset n i) - R p)

def edgeLength (κ e μ T P : ℝ) (f : Fields) : Prop :=
  ∀ n : ℕ, spacing n ≤ 1 → ∀ i : Axis,
    LengthBound T P (edgeProfile (fun z => onlyConfig ((velocityProfile
      (euler (continuumFlux κ e μ f)) - hamiltonianVelocity κ e μ f) z)) n i)

theorem edge_of_flux (κ e μ T : ℝ) (g : ι → Fields) (hf : ∀ a, RegularFields (g a))
    (h : UC 4 (fun a => physicalFlux κ e μ (g a))) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ a, edgeLength κ e μ T P (g a) := by
  have conf := uc_residual_config κ e μ g hf h
  let J := ι × {n : ℕ // spacing n ≤ 1} × Axis
  let R (j : J) (z : StagePoint) := onlyConfig ((velocityProfile
    (euler (continuumFlux κ e μ (g j.1))) - hamiltonianVelocity κ e μ (g j.1)) z)
  have both : UC 4 R := by
    have H := conf
    refine ⟨fun j => H.smooth j.1,fun K hc t ht => ?_⟩
    obtain ⟨C,hC,b⟩ := H.bound K hc t ht
    exact ⟨C,hC,fun j => b j.1⟩
  have off (n : ℕ) (i : Axis) : ‖edgeOffset n i‖ ≤ spacing n := by
    have hs : 0 < spacing n := Repair.ProductWords.step_pos _
    have val := forward_location_dist n i 0
    rw [forwardLocation,add_sub_cancel_left] at val
    simp only [edgeOffset,Prod.norm_def,norm_zero,max_le_iff]
    exact ⟨hs.le,hs.le,hs.le,val⟩
  have uc : UC 3 (fun j : J => edgeProfile (R j) j.2.1.val j.2.2) :=
    both.quotient (fun j => spacing j.2.1.val) (fun j => edgeOffset j.2.1.val j.2.2)
      (fun _ => Repair.ProductWords.step_pos _) (fun j => j.2.1.property) (fun _ => off _ _)
  obtain ⟨P,hP,bd⟩ := uniform_length T _ uc.smooth ((uc.diff (1,0)).diff (1,0))
  exact ⟨P,hP,fun a n hn i => bd (a,⟨n,hn⟩,i)⟩

open EMKG.Uniform.Torus Family
open CoupledSymbol (State)
open GravityEquation (fields Compatible rebuild)
open PositiveStep (ResidualBound)
variable {α : Type} [Fintype α]

theorem stage_edge_length (b : Module.Basis α ℝ State) (s : ℕ) (ord : 4 ≤ s)
    (κ e μ T : ℝ) {D W : Sets α} {C : ℝ}
    (d : Family.Domain D b (s+2) C) (kw : CompactRange W b (s+1)) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (m : ℕ) (w : SpaceN α m), w ∈ derivativeSpace b m →
      w ∈ D m → weaken α m w ∈ W m →
      edgeLength κ e μ T P (fields (freeze (poly b (s+2) w))) := by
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
  obtain ⟨P,hP,h⟩ := edge_of_flux κ e μ T g hf flux
  exact ⟨P,hP,fun m w hw hd hv => h ⟨m,w,hw,hd,hv⟩⟩

#print axioms stage_edge_length
end EMKG.Full.Length
