import RawSmoothBase

/-! The projected symmetrizer is smooth on the timelike chart, including
the extra symmetric magnetic directions. The input vectors may vary. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}

section Smooth

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D} {X : D → V}

theorem md_cd {u v : D → Matter} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun w => md (u w) (v w)) x := by
  unfold md dot
  fun_prop

theorem baseDot_cd {u v : D → Base} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun w => baseDot (u w) (v w)) x := by
  unfold baseDot dot
  refine ((hu.fst.inner (𝕜 := ℝ) hv.fst).add ?_).add ?_ <;> fun_prop

theorem gEnergy_cd (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u v : D → Grav} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun w => gEnergy (X w) (u w) (v w)) x := by
  have P := (cd_N hX).pow 2
  have U := contDiffAt_pi.mp hu.snd
  have V0 := contDiffAt_pi.mp hv.snd
  exact (hu.fst.inner (𝕜 := ℝ) hv.fst).add (ContDiffAt.sum fun i _ =>
    ContDiffAt.sum fun j _ => (P.mul (cd_inv hX ha.1.det_pos i j)).mul
      ((U i).inner (𝕜 := ℝ) (V0 j)))

theorem extendedMatter_cd (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u v : D → Matter} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun w => extendedMatter (X w) (u w) (v w)) x := by
  exact (md_cd (mAction_cd hX ha (mAlt.contDiff.contDiffAt.comp x hu))
    (mAlt.contDiff.contDiffAt.comp x hv)).add (md_cd
      (rest_cd hX ha (mSym.contDiff.contDiffAt.comp x hu)) (mSym.contDiff.contDiffAt.comp x hv))

theorem metric_cd (κ : ℝ) (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u v : D → State} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun w => metric κ (X w) (u w) (v w)) x := by
  exact (baseDot_cd hu.fst hv.fst).add ((gEnergy_cd hX ha
    (liftG_cd κ hX ha hu.snd.fst) (liftG_cd κ hX ha hv.snd.fst)).add
      (md_cd (rest_cd hX ha hu.snd.snd) hv.snd.snd))

private theorem core_cd {u : D → State} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun w => core (u w)) x :=
  hu.fst.prodMk (hu.snd.fst.prodMk contDiffAt_const)

theorem extendedMetric_cd (κ : ℝ) (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u v : D → State} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun w => extendedMetric κ (X w) (u w) (v w)) x :=
  (metric_cd κ hX ha (core_cd hu) (core_cd hv)).add
    (extendedMatter_cd hX ha hu.snd.snd hv.snd.snd)

theorem rawMetric_cd (κ : ℝ) (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u v : D → State} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun w => rawMetric κ (X w) (u w) (v w)) x :=
  (metric_cd κ hX ha (core_cd hu) (core_cd hv)).add
    (md_cd (mAction_cd hX ha hu.snd.snd) hv.snd.snd)

end Smooth

theorem extendedMetric_smooth (κ : ℝ) (u v : State) :
    ContDiffOn ℝ ∞ (fun w : State => extendedMetric κ w.1.1 u v)
      {w : State | w.1.1 ∈ admissibleConfigs} := by
  intro w hw
  have C : ContDiffAt ℝ ∞ (fun y : State => y.1.1) w := contDiffAt_id.fst.fst
  exact (extendedMetric_cd κ C hw (contDiffAt_const (c:=u))
    (contDiffAt_const (c:=v))).contDiffWithinAt

#print axioms extendedMetric_smooth
#print axioms extendedMetric_cd
#print axioms rawMetric_cd
end EMKG.Full.Geometry.Charged.Jets.Hyper
