import GaugeFrame
/-! Symplectic projection of a velocity removes only the two gauge
slots in each gravitational canonical pair. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}


def metricPart : V →L[ℝ] V := bounded {
  toFun := fun v => packInitial (q v,0,0)
  map_add' := by
    intro x y
    rw [← map_add]
    congr 1
    ext i j
    all_goals simp [q,add_div]
  map_smul' := by
    intro r x
    change packInitial _ = r • packInitial _
    rw [← map_smul]
    congr 1
    ext i j
    all_goals simp [q,mul_div_assoc]
}

def physicalPart (v : CanonicalPoint) : CanonicalPoint :=
  ((metricPart v.1.1,metricPart v.1.2),v.2)

theorem part_smooth {u : SpaceTime → CanonicalPoint} (h : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun z => physicalPart (u z)) :=
  ((metricPart.contDiff.comp h.fst.fst).prodMk (metricPart.contDiff.comp h.fst.snd)).prodMk h.snd

theorem metric_adjoint (v w : V) : ⟪v,metricPart w⟫ = ⟪metricPart v,w⟫ := by
  change ⟪v,packInitial (q w,0,0)⟫ = ⟪packInitial (q v,0,0),w⟫
  simp [packInitial,bounded,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_succ,q,index]

theorem omega_adj (u v : CanonicalPoint) :
    pointOmega u (physicalPart v) = - pointOmega v (physicalPart u) := by
  unfold pointOmega physicalPart dot
  dsimp only
  rw [metric_adjoint,metric_adjoint,real_inner_comm (metricPart u.1.1),
    real_inner_comm (metricPart u.1.2)]
  simp only [mul_comm]
  ring

theorem pack_split (v : V) (x : ℝ) (u : Spatial) :
    packInitial (q v,x,u) = metricPart v + packInitial (0,x,u) := by
  change _ = packInitial (q v,0,0) + _
  rw [← map_add]
  simp


def frozenFrame (f : Fields) (s : Scalar) (b : Axis → Scalar) :=
  frame f (freezeTest s) (fun i => freezeTest (b i))

theorem frozen_regular (hf : RegularFields f) (S : Test s) (B : ∀ i, Test (b i))
    (p : ∀ z, 0 < s z) : RegularFields (frozenFrame f s b) :=
  frame_regular hf (frozen_test S).left (fun i => (frozen_test (B i)).left)
    (fun z => p (0,z.2))

theorem frozen_periodic (hp : PeriodicFields f) (S : Test s) (B : ∀ i, Test (b i)) :
    PeriodicFields (frozenFrame f s b) :=
  frame_periodic hp ((frozen_test S).periodic trivial)
    (fun i => (frozen_test (B i)).periodic trivial)

theorem frozen_time (hf : RegularFields f) (hr : RegularFields (frozenFrame f s b))
    (z : SpaceTime) :
    timeField (frozenFrame f s b) z = physicalPart (timeField f z) := by
  let c := packInitial (0,freezeTest s z,fun i => freezeTest (b i) z)
  have E : (fun r : ℝ => (frozenFrame f s b).X (z + r • timeAxis)) =
      fun r : ℝ => metricPart (f.X (z+r • timeAxis)) + c := by
    funext r
    have Z : (z + r • timeAxis).2 = z.2 := by
      change z.2 + r • (0:Spatial) = z.2
      simp
    simp only [frozenFrame,frame,pack_split,freezeTest,Z,c]
  have A := Gowdy.line_derivative hr.X z timeAxis
  rw [E] at A
  have U := A.unique ((metricPart.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (Gowdy.line_derivative hf.X z timeAxis)).add_const c)
  have V := (Gowdy.line_derivative hr.P z timeAxis).unique
    (metricPart.hasFDerivAt.comp_hasDerivAt (0:ℝ) (Gowdy.line_derivative hf.P z timeAxis))
  unfold timeField physicalPart
  rw [U,V]
  rfl

#print axioms frozen_time
#print axioms omega_adj

end ADM

end EMKG.Full.Geometry.Charged.Jets
