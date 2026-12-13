import RawSym
import GeometricChart

/-! Local smoothness of the basic transformations and matter matrices
on the open timelike domain. No hypothesis on derivatives of a solution. -/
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

theorem liftG_cd (κ : ℝ) (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u : D → Grav} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun w => liftG κ (X w) (u w)) x := by
  have P := (reduceData_order ∞ κ (X x,u x) ha.1.det_pos ha.2.1).comp x (hX.prodMk hu)
  exact P.prodMk hu.snd

theorem backG_cd (κ : ℝ) (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u : D → Grav} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun w => backG κ (X w) (u w)) x := by
  have P := (recover_order ∞ κ (X x,u x) ha.1 ha.2.1).comp x (hX.prodMk hu)
  exact P.prodMk hu.snd

theorem rest_cd (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u : D → Matter} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun w => rest (X w) (u w)) x := by
  have N0 := cd_N hX
  have V0 := cd_vol hX ha.1.det_pos
  have I := cd_inv hX ha.1.det_pos
  have A := N0.div V0 (show vol (X x) ≠ 0 from (Real.sqrt_pos.mpr ha.1.det_pos).ne')
  have B := N0.mul V0
  have W := contDiffAt_pi.mp hu.snd.fst
  have E := contDiffAt_pi.mp hu.snd.snd.fst
  have F (k l : Axis) := contDiffAt_pi.mp (contDiffAt_pi.mp hu.snd.snd.snd k) l
  refine (A.smul hu.fst).prodMk ((contDiffAt_pi.mpr fun i => ?_).prodMk
    ((contDiffAt_pi.mpr fun i => ?_).prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_)))
  · exact B.smul (ContDiffAt.sum fun j _ => (I i j).smul (W j))
  · exact A.mul (ContDiffAt.sum fun j _ => (cd_q hX i j).mul (E j))
  · exact (B.div_const 2).mul (ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
      ((I i k).mul (I j l)).mul (F k l))

theorem mixed_cd (hX : ContDiffAt ℝ ∞ X x) {u : D → Matter} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun w => mixed (shift (X w)) (u w)) x := by
  have B := cd_shift hX
  have W := contDiffAt_pi.mp hu.snd.fst
  have E := contDiffAt_pi.mp hu.snd.snd.fst
  have F (k l : Axis) := contDiffAt_pi.mp (contDiffAt_pi.mp hu.snd.snd.snd k) l
  exact (ContDiffAt.sum fun i _ => (B i).smul (W i)).prodMk
    ((contDiffAt_pi.mpr fun i => (B i).smul hu.fst).prodMk
      ((contDiffAt_pi.mpr fun j => ContDiffAt.sum fun i _ => (B i).mul (F i j)).prodMk
      (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (B i).mul (E j))))

theorem mAction_cd (hX : ContDiffAt ℝ ∞ X x) (ha : X x ∈ admissibleConfigs)
    {u : D → Matter} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun w => mAction (X w) (u w)) x :=
  (rest_cd hX ha hu).add (mixed_cd hX hu)

#print axioms liftG_cd
#print axioms backG_cd
#print axioms mAction_cd
end EMKG.Full.Geometry.Charged.Jets.Hyper
