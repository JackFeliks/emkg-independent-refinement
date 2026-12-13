import RawSmoothSource

/-! Joint smoothness in each independent first-order state and its
spatial derivative array. No closedness of the derivative array is used. -/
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

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D} {X : D → V}

theorem gDiff_cd (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u : D → Axis → Grav} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun w => gDiff (X w) (u w)) x := by
  have B := cd_shift hX
  have A (i j : Axis) : ContDiffAt ℝ ∞ (fun w => speed (X w) i j) x :=
    ((cd_N hX).pow 2).mul (cd_inv hX ha.1.det_pos i j)
  have U (i) := contDiffAt_pi.mp hu i
  have V (i j) := contDiffAt_pi.mp (U i).snd j
  exact ((ContDiffAt.sum fun i _ => (B i).smul (U i).fst).add
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (A i j).smul (V i j))).prodMk
    (contDiffAt_pi.mpr fun j =>
      (ContDiffAt.sum fun i _ => (B i).smul (V i j)).add (U j).fst)

theorem rawOperator_cd (κ : ℝ) (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u : D → Axis → State} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun w => rawOperator κ (X w) (u w)) x := by
  have U (i) := contDiffAt_pi.mp hu i
  have G := contDiffAt_pi.mpr (fun i => liftG_cd κ hX ha (U i).snd.fst)
  have H := contDiffAt_pi.mpr (fun i => mAction_cd hX ha (U i).snd.snd)
  exact ((ContDiffAt.sum fun i _ => (cd_shift hX i).smul (U i).fst.fst).prodMk
    contDiffAt_const).prodMk ((backG_cd κ hX ha (gDiff_cd hX ha G)).prodMk
      (mRate_smooth.contDiffAt.comp x H))

theorem rawRHS_smooth (κ e μ : ℝ) {s : State} (ha : s.1.1 ∈ admissibleConfigs)
    (D : Axis → State) :
    ContDiffAt ℝ ∞ (fun w : State × (Axis → State) => rawRHS κ e μ w.1 w.2) (s,D) := by
  have I : ContDiffAt ℝ ∞ (fun w : State × (Axis → State) => w) (s,D) := contDiffAt_id
  have H := rawSource_smooth κ e μ (s:=s) ha
  have A := H.comp (s,D) I.fst
  have B : ContDiffAt ℝ ∞ (fun w : State × (Axis → State) => rawOperator κ w.1.1.1 w.2) (s,D) :=
    rawOperator_cd κ (X:=fun w : State × (Axis → State) => w.1.1.1) I.fst.fst.fst ha I.snd
  exact A.add B

theorem projectedRHS_smooth (κ e μ : ℝ) {s : State} (ha : s.1.1 ∈ admissibleConfigs)
    (D : Axis → State) :
    ContDiffAt ℝ ∞ (fun w : State × (Axis → State) => projectedRHS κ e μ w.1 w.2) (s,D) :=
  (rawRHS_smooth κ e μ ha (fun i => projectState (D i))).comp (s,D)
    (contDiffAt_fst.prodMk (contDiffAt_pi.mpr fun i =>
      projectState.contDiff.contDiffAt.comp (s,D) (contDiffAt_pi.mp contDiffAt_snd i)))

theorem projectedMatrix_smooth (κ : ℝ) {X : V} (ha : X ∈ admissibleConfigs)
    (ξ : Spatial) (u : State) :
    ContDiffAt ℝ ∞ (fun w : V × State => projectedMatrix κ w.1 ξ w.2) (X,u) := by
  have H : ContDiffAt ℝ ∞ (fun w : V × State => rawOperator κ w.1
      (fun i => ξ i • projectState w.2)) (X,u) :=
    rawOperator_cd κ contDiffAt_fst ha (contDiffAt_pi.mpr fun i =>
      (contDiffAt_const (c:=ξ i)).fun_smul (projectState.contDiff.contDiffAt.comp (X,u) contDiffAt_snd))
  simp only [raw_rank] at H
  exact H

#print axioms rawRHS_smooth
#print axioms projectedRHS_smooth
#print axioms projectedMatrix_smooth
end EMKG.Full.Geometry.Charged.Jets.Hyper
