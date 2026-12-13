import HyperSystem

/-! Independent first-order state, using transport of X and unmodified
matter principal part. This differs from the Gauss-substituted system. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


def flux (κ e μ : ℝ) (s : State) := jetFlux κ e μ (embed e s.1 s.2)

def rawSource (κ e μ : ℝ) (s : State) : State :=
  push e (embed e s.1 s.2) (flux κ e μ s) 0 +
    ((-(∑ i, shift s.1.1 i • s.2.1.2 i),0,0), spatial (lowerFlux κ s))

def rawOperator (κ : ℝ) (X : V) (D : Axis → State) : State :=
  ((∑ i, shift X i • (D i).1.1,0,0),
    backG κ X (gDiff X (fun i => liftG κ X (D i).2.1)),
    mRate (fun i => mAction X (D i).2.2))

def rawRHS (κ e μ : ℝ) (s : State) (D : Axis → State) : State :=
  rawSource κ e μ s + rawOperator κ s.1.1 D

def RawSystem (κ e μ T : ℝ) (v : SpaceTime → State) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ x : Spatial,
    dt v (t,x) = rawRHS κ e μ (v (t,x)) (spatialD v (t,x))

def YOk (v : SpaceTime → State) (z : SpaceTime) : Prop :=
  ∀ i, (v z).2.1.2 i = (spatialD v z i).1.1

theorem embed_smooth (e : ℝ) : ContDiff ℝ ∞ (fun s : State => embed e s.1 s.2) := by
  unfold embed connection
  fun_prop

theorem flux_smooth (κ e μ : ℝ) {v : SpaceTime → State} (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1) :
    ContDiff ℝ ∞ (fun w => flux κ e μ (v w)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact ((jetFlux_analytic κ e μ (j:=embed e (v z).1 (v z).2)
    (hd z) (hn z)).of_le (by simp)).comp z ((embed_smooth e).comp hv).contDiffAt

#print axioms flux_smooth
end EMKG.Full.Geometry.Charged.Jets.Hyper
