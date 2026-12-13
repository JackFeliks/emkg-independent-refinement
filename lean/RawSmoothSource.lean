import RawSmoothBase

/-! The derivative-free source of the transported system is smooth,
including its differentiated Hamiltonian gradient and the connection. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

variable {s : State}

theorem flux_cd (κ e μ : ℝ) (ha : s.1.1 ∈ admissibleConfigs) :
    ContDiffAt ℝ ∞ (flux κ e μ) s :=
  ((jetFlux_analytic κ e μ (j:=embed e s.1 s.2) ha.1.det_pos ha.2.1).of_le
    (by simp)).comp s (embed_smooth e).contDiffAt

theorem lowerFlux_cd (κ : ℝ) (ha : s.1.1 ∈ admissibleConfigs) :
    ContDiffAt ℝ ∞ (lowerFlux κ) s := by
  have E : 0 < (q (originL s).1.1).det := by
    change 0 < (q (origin s).1.1).det
    rw [origin_eq]
    exact ha.1.det_pos
  have N0 : 0 < N (originL s).1.1 := by
    change 0 < N (origin s).1.1
    rw [origin_eq]
    exact ha.2.1
  have J := jetFlux_analytic κ 0 0 (j:=originL s) E N0
  have H := (J.fderiv_right (m:=∞) (by simp)).comp s originL.contDiff.contDiffAt
  have G : ContDiff ℝ ∞ fixed := by unfold fixed; fun_prop
  have I : ContDiffAt ℝ ∞ (fun w : State => w) s := contDiffAt_id
  apply contDiffAt_pi.mpr
  intro i
  exact takeL.contDiff.contDiffAt.comp s
    (H.clm_apply (G.contDiffAt.comp s (contDiffAt_pi.mp I.snd.fst.snd i)))

theorem push_cd (κ e μ : ℝ) (ha : s.1.1 ∈ admissibleConfigs) :
    ContDiffAt ℝ ∞ (fun w : State => push e (embed e w.1 w.2) (flux κ e μ w) 0) s := by
  have J := ((observe_smooth e).fderiv_right (m:=∞) (by simp)).comp (embed_smooth e)
  have L := (prolongAssemble_analytic.of_le (show (∞ : WithTop ENat) ≤ ω by simp)).contDiffAt.comp s
    ((flux_cd κ e μ ha).prodMk (contDiffAt_const (c:=(0 : Axis → OJet))))
  exact J.contDiffAt.clm_apply L.snd

theorem mRate_smooth : ContDiff ℝ ∞ mRate := by
  unfold mRate
  fun_prop

theorem spatial_smooth : ContDiff ℝ ∞ spatial := by
  unfold spatial gRate mRate
  fun_prop

theorem rawSource_smooth (κ e μ : ℝ) (ha : s.1.1 ∈ admissibleConfigs) :
    ContDiffAt ℝ ∞ (rawSource κ e μ) s := by
  have I : ContDiffAt ℝ ∞ (fun w : State => w) s := contDiffAt_id
  have B : ContDiffAt ℝ ∞ (fun w : State => ∑ i, shift w.1.1 i • w.2.1.2 i) s :=
    ContDiffAt.sum fun i _ => (cd_shift I.fst.fst i).smul (contDiffAt_pi.mp I.snd.fst.snd i)
  exact (push_cd κ e μ ha).add ((B.neg.prodMk contDiffAt_const).prodMk
    (spatial_smooth.contDiffAt.comp s (lowerFlux_cd κ ha)))

#print axioms rawSource_smooth
end EMKG.Full.Geometry.Charged.Jets.Hyper
