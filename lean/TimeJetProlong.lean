import TimeJetAnalytic
import TimeJetProlongAlgebra

/-! First-order form of the Hamiltonian system after adjoining its spatial
configuration derivatives. The flux and its first derivatives determine the
configuration rates, their spatial derivatives and the momentum rates. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 240000

variable {κ e μ : ℝ} {f b : Fields} {n : ℕ}

def jetFlux (κ e μ : ℝ) (j : OJet) : OJet :=
  represent (fderiv ℝ (continuumDensity κ e μ) j)

def fluxData (κ e μ : ℝ) (p : OJet × (Axis → OJet)) : OJet × (Axis → OJet) :=
  (jetFlux κ e μ p.1,fun i => fderiv ℝ (jetFlux κ e μ) p.1 (p.2 i))

/-- The rates of the configuration variables contain no derivatives of flux. -/
def configFlux (j : OJet) := (j.1.2.1,j.2.2.1.2,j.2.1.2)

theorem density_at_jet (κ e μ : ℝ) {j : OJet} (hd : 0 < (q j.1.1).det) (hn : 0 < N j.1.1) :
    ContDiffAt ℝ ω (continuumDensity κ e μ) j := by
  rw [density_zero]
  let J := fun y : OJet => identify y
  have H : ContDiffAt ℝ ω J j := identify.contDiff.contDiffAt
  have a := H.fst.fst
  exact (gravity_contDiffAt κ a H.fst.snd.fst H.fst.snd.snd.fst H.fst.snd.snd.snd hd hn).add
    (MatterLift.orientedEnergy_contDiffAt e μ (q := fun w => q (J w).1.1)
      (inv := fun w => inv (J w).1.1) (β := fun w => shift (J w).1.1)
      (t:=fun _ => 0) contDiffAt_const (cd_q a) (cd_inv a hd) (cd_vol a hd) (cd_N a) (cd_shift a)
      H.snd.fst.fst H.snd.fst.snd H.snd.snd (Real.sqrt_pos.mpr hd))

theorem jetFlux_analytic (κ e μ : ℝ) {j : OJet} (hd : 0 < (q j.1.1).det) (hn : 0 < N j.1.1) :
    ContDiffAt ℝ ω (jetFlux κ e μ) j := by
  have C : ContDiff ℝ ω represent := by
    unfold represent
    exact ContinuousLinearMap.contDiff _
  exact C.contDiffAt.comp j ((density_at_jet κ e μ hd hn).fderiv_right (m:=ω) (by simp))

theorem fluxData_analytic (κ e μ : ℝ) {p : OJet × (Axis → OJet)}
    (hd : 0 < (q p.1.1.1).det) (hn : 0 < N p.1.1.1) :
    ContDiffAt ℝ ω (fluxData κ e μ) p := by
  have H := jetFlux_analytic (j:=p.1) κ e μ hd hn
  refine (H.comp p contDiffAt_fst).prodMk (contDiffAt_pi.mpr fun i => ?_)
  exact ((H.fderiv_right (m:=ω) (by simp)).comp p contDiffAt_fst).clm_apply
    (contDiffAt_pi.mp contDiffAt_snd i)

theorem fluxData_eq (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    fluxData κ e μ (fieldJet f z,spatialD (fieldJet f) z) =
      (continuumFlux κ e μ f z,spatialD (continuumFlux κ e μ f) z) := by
  have H := (jetFlux_analytic (j:=fieldJet f z) κ e μ (hf.det z) (hf.lapse z)).differentiableAt
    (by simp)
  have D := (H.hasFDerivAt.comp z ((jet_smooth hf).differentiable (by simp) z).hasFDerivAt).fderiv
  refine Prod.ext rfl (funext fun i => ?_)
  exact congrArg (fun L : SpaceTime →L[ℝ] OJet => L (direction i)) D.symm

theorem config_gradient (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    spatialD (fun w => configFlux (continuumFlux κ e μ f w)) z =
      fun i => configFlux (spatialD (continuumFlux κ e μ f) z i) := by
  have H := ((continuumFlux_smooth κ e μ f hf).differentiable (by simp) z).hasFDerivAt
  have D := (H.fst.snd.fst.prodMk (H.snd.snd.fst.snd.prodMk H.snd.fst.snd)).fderiv
  funext i
  exact congrArg (fun L : SpaceTime →L[ℝ] (V × (Axis → ℝ) × Repair.Midpoint.Plane) =>
    L (direction i)) D

/-- Only the jet part of the state and its first spatial derivatives enter. -/
def prolongInput (p : Prolonged × (Axis → Prolonged)) : OJet × (Axis → OJet) :=
  (p.1.2,fun i => (p.2 i).2)

def prolongAssemble (p : OJet × (Axis → OJet)) : Prolonged :=
  packExtended (assemble p,fun i => configFlux (p.2 i))

def prolongRHS (κ e μ : ℝ) (p : Prolonged × (Axis → Prolonged)) : Prolonged :=
  prolongAssemble (fluxData κ e μ (prolongInput p))

theorem input_analytic : ContDiff ℝ ω prolongInput := by
  unfold prolongInput
  fun_prop

theorem prolongAssemble_analytic : ContDiff ℝ ω prolongAssemble := by
  have H : ContDiff ℝ ω assemble := by unfold assemble; fun_prop
  have J : ContDiff ℝ ω (fun p : OJet × (Axis → OJet) => fun i => configFlux (p.2 i)) := by
    unfold configFlux
    fun_prop
  exact packExtended_analytic.comp (H.prodMk J)

theorem prolong_rhs_analytic {p : Prolonged × (Axis → Prolonged)} (κ e μ : ℝ)
    (hd : 0 < (q p.1.2.1.1).det) (hn : 0 < N p.1.2.1.1) :
    AnalyticAt ℝ (prolongRHS κ e μ) p := by
  have H := fluxData_analytic (p:=prolongInput p) κ e μ hd hn
  exact (prolongAssemble_analytic.contDiffAt.comp p (H.comp p input_analytic.contDiffAt)).analyticAt

theorem prolong_analytic (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    AnalyticAt ℝ (prolongRHS κ e μ) (prolong f z,spatialD (prolong f) z) :=
  prolong_rhs_analytic κ e μ (hf.det z) (hf.lapse z)

theorem prolong_smooth (hf : RegularFields f) : ContDiff ℝ ∞ (prolong f) :=
  (field_smooth hf).prodMk (jet_smooth hf)

theorem prolongInput_eq (hf : RegularFields f) (z : SpaceTime) :
    prolongInput (prolong f z,spatialD (prolong f) z) =
      (fieldJet f z,spatialD (fieldJet f) z) := by
  have H := (((field_smooth hf).differentiable (by simp) z).hasFDerivAt.prodMk
    ((jet_smooth hf).differentiable (by simp) z).hasFDerivAt).fderiv
  refine Prod.ext rfl (funext fun i => ?_)
  exact congrArg (fun L : SpaceTime →L[ℝ] Prolonged => (L (direction i)).2) H

/-- The spatial operator on the prolonged state agrees exactly with the
Hamiltonian velocity and the configuration gradients of that velocity. -/
theorem prolong_rhs_eq (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    prolongRHS κ e μ (prolong f z,spatialD (prolong f) z) =
      packExtended (flow κ e μ f z,spatialD (fun w => conf (flow κ e μ f w)) z) := by
  rw [prolongRHS,prolongInput_eq hf,fluxData_eq κ e μ hf]
  have H : spatialD (fun w => conf (flow κ e μ f w)) z =
      fun i => configFlux (spatialD (continuumFlux κ e μ f) z i) :=
    config_gradient κ e μ hf z
  rw [H]
  rfl

theorem prolong_contact (hf : RegularFields f) (h : SolvesTo κ e μ n f) :
    Contact n (dt (prolong f)) (fun z => prolongRHS κ e μ (prolong f z,spatialD (prolong f) z)) := by
  unfold SolvesTo at h
  have U := smooth_dt (field_smooth hf)
  have V := flow_smooth κ e μ hf
  have C : ContDiff ℝ ∞ conf := conf_analytic.of_le (by simp)
  have P : ContDiff ℝ ∞ packExtended := packExtended_analytic.of_le (by simp)
  have J := h.comp U V (F:=conf) (fun _ => C.contDiffAt) (fun _ => C.contDiffAt)
  have G := J.gradient (C.comp U) (C.comp V)
  have W := h.pair G U V (smooth_spatial (C.comp U)) (smooth_spatial (C.comp V))
  simp only [dt_prolong hf,prolong_rhs_eq κ e μ hf]
  exact W.comp (U.prodMk (smooth_spatial (C.comp U))) (V.prodMk (smooth_spatial (C.comp V)))
    (F:=packExtended) (fun _ => P.contDiffAt) (fun _ => P.contDiffAt)

theorem prolong_all (h : ∀ n : ℕ, Approx κ e μ b n f) :
    ContDiff ℝ ∞ (prolong f) ∧
    (∀ z, AnalyticAt ℝ (prolongRHS κ e μ) (prolong f z,spatialD (prolong f) z)) ∧
    ∀ n : ℕ, Contact n (dt (prolong f))
      (fun z => prolongRHS κ e μ (prolong f z,spatialD (prolong f) z)) :=
  ⟨prolong_smooth (h 0).regular,prolong_analytic κ e μ (h 0).regular,
    fun n => prolong_contact (h n).regular (h n).solves⟩

#print axioms prolong_all
end EMKG.Full.Geometry.Charged.Jets
