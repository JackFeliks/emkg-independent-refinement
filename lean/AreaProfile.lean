import AreaSlot

/-! Compatible fields reconstruct each oriented observation by fixed
translations and averages of the continuum jet. -/
noncomputable section
namespace EMKG.Full.Length
open EMKG.Uniform.Torus
open GravityEquation (fields state_fields rebuild rebuild_state Compatible)
open CoupledSymbol (State)
open scoped ContDiff
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {ι : Type}

theorem compatible_jet_uc (u : ι → Spatial → State) (hu : UC 4 u)
    (co : ∀ a, Compatible (Family.freeze (u a))) :
    UC 4 (fun a => fieldJet (fields (Family.freeze (u a)))) := by
  have eq (a : ι) : fieldJet (fields (Family.freeze (u a))) =
      fun z => rebuild (u a z.2) := by
    funext z
    rw [← rebuild_state, state_fields _ (co a)]
    rfl
  simp_rw [eq]
  exact (hu.clm rebuild).pre Prod.snd contDiff_snd

theorem gravity_uc (f : ι → Fields) (h : UC 4 (fun a => fieldJet (f a))) :
    UC 4 (fun a (p : SignedPoint) =>
      gravityProfile (f a).X (f a).P (p.2.1,p.1,p.2.2)) := by
  have v (i : Axis) (b : ℝ) : UC 4 (fun a (p : SignedPoint) =>
      ray (f a).X i (p.2.1,p.1,p.2.2) b) := by
    let m (q : SignedPoint × ℝ) := q.1.2 + q.2 • ((b*q.1.1) • direction i)
    have sm : ContDiff ℝ ∞ m := by unfold m; fun_prop
    exact ((h.fst.snd.snd.fst.eval i).pre m sm).avg
  have base := h.fst.pre (Prod.snd : SignedPoint → SpaceTime) contDiff_snd
  have y (i : Axis) := ((v i 1).add (v i (-1))).smul 2⁻¹
  have z (i : Axis) := ((v i 1).sub (v i (-1))).smul 2⁻¹
  exact base.fst.pair (base.snd.fst.pair ((UC.pi _ y).pair (UC.pi _ z)))

theorem profile_uc (u : ι → Spatial → State) (hu : UC 4 u)
    (co : ∀ a, Compatible (Family.freeze (u a)))
    (hf : ∀ a, RegularFields (fields (Family.freeze (u a)))) :
    UC 4 (fun a => oProfile (fields (Family.freeze (u a)))) := by
  let f (a : ι) := fields (Family.freeze (u a))
  have h : UC 4 (fun a => fieldJet (f a)) := compatible_jet_uc u hu co
  have base := h.snd.fst.pre (Prod.snd : SignedPoint → SpaceTime) contDiff_snd
  have link (i : Axis) : UC 4 (fun a => edgeAverage ((f a).A i) (direction i)) := by
    let m (q : SignedPoint × ℝ) := q.1.2 + (q.2*q.1.1) • direction i
    have sm : ContDiff ℝ ∞ m := by unfold m; fun_prop
    exact ((h.snd.snd.fst.fst.eval i).pre m sm).avg
  have edge (i : Axis) : UC 4 (fun a (p : SignedPoint) =>
      (f a).E i (p.2 + (p.1/2) • direction i)) :=
    (h.snd.snd.fst.snd.eval i).pre (fun p : SignedPoint =>
      p.2 + (p.1/2) • direction i) (by fun_prop)
  have shift (i : Axis) : UC 4 (fun a (p : SignedPoint) =>
      (f a).φ (p.2 + p.1 • direction i)) :=
    h.snd.fst.fst.pre (fun p : SignedPoint => p.2 + p.1 • direction i) (by fun_prop)
  have scalar (i : Axis) : UC 4 (fun a => signedQuotient (f a).φ (direction i)) := by
    let m (q : SignedPoint × ℝ) := q.1.2 + q.2 • (q.1.1 • direction i)
    have sm : ContDiff ℝ ∞ m := by unfold m; fun_prop
    exact ((h.snd.snd.snd.fst.snd.eval i).pre m sm).avg
  have curl (i : Axis) := UC.pi _ (curl_uc u hu co hf i)
  exact (gravity_uc f h).pair (base.pair
    (((UC.pi _ link).pair (UC.pi _ edge)).pair
      (((UC.pi _ shift).pair (UC.pi _ scalar)).pair (UC.pi _ curl))))

#print axioms compatible_jet_uc
#print axioms gravity_uc
#print axioms profile_uc
end EMKG.Full.Length
