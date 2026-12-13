import VariationalLaw
import ContinuumLimit

/-! Locality in time. Neither the variational law in the slab nor its
numerical conclusion depends on the fields away from the slab. -/
noncomputable section
namespace EMKG.Full
open Set Filter
open scoped Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 140000

def AgreeAt (t : ℝ) (f g : Fields) : Prop :=
  ∀ᶠ s in 𝓝 t, ∀ x : Spatial, fieldValue f (s,x) = fieldValue g (s,x)

namespace AgreeAt
variable {t : ℝ} {f g : Fields} (h : AgreeAt t f g)
include h

theorem near (x : Spatial) : fieldValue f =ᶠ[𝓝 (t,x)] fieldValue g := by
  have H : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (t,x)) (𝓝 t) :=
    continuous_fst.continuousAt
  filter_upwards [H.eventually h] with z hz
  exact hz z.2

theorem perturbation (u : Fields) (r : ℝ) :
    AgreeAt t (perturb f u r) (perturb g u r) := by
  filter_upwards [h] with s hs x
  rw [fieldValue_perturb,fieldValue_perturb,hs x]

theorem jets (x : Spatial) : fieldJet f (t,x) = fieldJet g (t,x) := by
  have H := h.near x
  have X : f.X =ᶠ[𝓝 (t,x)] g.X := H.mono fun _ e => congrArg (fun y => y.1.1) e
  have φ : f.φ =ᶠ[𝓝 (t,x)] g.φ := H.mono fun _ e => congrArg (fun y => y.2.1.2) e
  have A (i : Axis) : f.A i =ᶠ[𝓝 (t,x)] g.A i :=
    H.mono fun _ e => congrArg (fun y => y.2.1.1 i) e
  have he := H.self_of_nhds
  have P : f.P (t,x) = g.P (t,x) := congrArg (fun y => y.1.2) he
  have E (i : Axis) : f.E i (t,x) = g.E i (t,x) := congrArg (fun y => y.2.2.1 i) he
  have p : f.p (t,x) = g.p (t,x) := congrArg (fun y => y.2.2.2) he
  have DX : spatialD f.X (t,x) = spatialD g.X (t,x) := by
    funext i; rw [spatialD,spatialD,X.fderiv_eq]
  have Dφ : spatialD f.φ (t,x) = spatialD g.φ (t,x) := by
    funext i; rw [spatialD,spatialD,φ.fderiv_eq]
  have DA (i : Axis) : spatialD (f.A i) (t,x) = spatialD (g.A i) (t,x) := by
    funext j; rw [spatialD,spatialD,(A i).fderiv_eq]
  simp only [fieldJet,X.self_of_nhds,φ.self_of_nhds,fun i => (A i).self_of_nhds,
    P,E,p,DX,Dφ,DA]

theorem times (x : Spatial) : timeField f (t,x) = timeField g (t,x) := by
  have H := h.near x
  have X : f.X =ᶠ[𝓝 (t,x)] g.X := H.mono fun _ e => congrArg (fun y => y.1.1) e
  have P : f.P =ᶠ[𝓝 (t,x)] g.P := H.mono fun _ e => congrArg (fun y => y.1.2) e
  have φ : f.φ =ᶠ[𝓝 (t,x)] g.φ := H.mono fun _ e => congrArg (fun y => y.2.1.2) e
  have p : f.p =ᶠ[𝓝 (t,x)] g.p := H.mono fun _ e => congrArg (fun y => y.2.2.2) e
  have A (i : Axis) : f.A i =ᶠ[𝓝 (t,x)] g.A i :=
    H.mono fun _ e => congrArg (fun y => y.2.1.1 i) e
  have E (i : Axis) : f.E i =ᶠ[𝓝 (t,x)] g.E i :=
    H.mono fun _ e => congrArg (fun y => y.2.2.1 i) e
  have DA (i : Axis) : fderiv ℝ (f.A i) (t,x) = fderiv ℝ (g.A i) (t,x) := (A i).fderiv_eq
  have DE (i : Axis) : fderiv ℝ (f.E i) (t,x) = fderiv ℝ (g.E i) (t,x) := (E i).fderiv_eq
  simp only [timeField,X.fderiv_eq,P.fderiv_eq,φ.fderiv_eq,p.fderiv_eq,DA,DE]

theorem samples (n : ℕ) : samplePhase f n t = samplePhase g n t := by
  have e := (show ∀ᶠ s in 𝓝 t, ∀ x, fieldValue f (s,x) = fieldValue g (s,x) from h).self_of_nhds
  have H (i : Axis) (x : Spatial) : f.A i (t,x) = g.A i (t,x) :=
    congrArg (fun y => y.2.1.1 i) (e x)
  have E (i : Axis) (x : Spatial) : f.E i (t,x) = g.E i (t,x) :=
    congrArg (fun y => y.2.2.1 i) (e x)
  unfold samplePhase
  refine Prod.ext (Prod.ext (funext fun x => congrArg (fun y => y.1.1) (e _))
    (funext fun x => congrArg (fun y => y.1.2) (e _))) (Prod.ext (Prod.ext ?_
      (funext fun x => congrArg (fun y => y.2.1.2) (e _))) (Prod.ext ?_
        (funext fun x => congrArg (fun y => y.2.2.2) (e _))))
  · funext i x
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [direction,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,H]
  · funext i x
    simp only [direction,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,E]

end AgreeAt

theorem variational_local {κ e μ τ : ℝ} {f g : Fields} (h : ∀ t ∈ Icc 0 τ, AgreeAt t f g)
    (law : VariationalLaw κ e μ τ f) : VariationalLaw κ e μ τ g := by
  intro t ht u hu pu
  have D := law t ht u hu pu
  simp only [continuumH, spatialIntegral, fun r => ((h t ht).perturbation u r).jets,
    (h t ht).times] at D
  exact D

#print axioms AgreeAt.samples
#print axioms variational_local
end EMKG.Full
