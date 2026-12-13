import RawTrace
import HyperRecovery
import SmoothEndpoint
import PeriodicGerm
import SymmetricCauchy

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Set Filter Metric
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f b : Fields} {v w : SpaceTime → State}
open SmoothLimit Repair.Midpoint Repair.Midpoint.Gauge

theorem ProjectedSystem.develop (R : ProjectedSystem κ e μ T v)
    (hk : κ ≠ 0) (ht : 0 < T) (hb : RegularFields b)
    (hv : ContDiff ℝ ∞ v) (p : FieldPeriodic v)
    (ha : ∀ z, (v z).1.1 ∈ admissibleConfigs)
    (eq : ∀ x : Spatial, v (0,x) = vars e b (0,x)) :
    Development κ e μ T b (decode v) := by
  have H := R.raw hv (trace_skew eq)
  have hq := fun z => (ha z).1
  have hn := fun z => (ha z).2.1
  exact decode_development hk ht hb hv p hq hn eq H
    (recover_Y hk hv p hq hn H (fun x => (trace_compatible hv hb eq x).1))

def region : Set State := {s | s.1.1 ∈ admissibleConfigs}

theorem region_open : IsOpen region :=
  admissible_open.preimage (show Continuous (fun s : State => s.1.1) from continuous_fst.fst)

def form (κ : ℝ) (s : State) := extendedMetric κ s.1.1
def coefficient (κ : ℝ) (s : State) (i : Axis) := projectedMatrix κ s.1.1 (Pi.single i 1)

theorem localize (hk : κ ≠ 0) (hb : RegularFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    {r : ℝ} (hr : 0 < r)
    (hv : ∀ z : SpaceTime, z.1 ∈ Ioo (-r) r → ContDiffAt ℝ ∞ v z) (hp : FieldPeriodic v)
    (eq : ∀ x : Spatial, v (0,x) = vars e b (0,x))
    (law : ∀ t ∈ Ioo (-r) r, ∀ x : Spatial,
      dt v (t,x) = projectedRHS κ e μ (v (t,x)) (spatialD v (t,x))) :
    ∃ (f : Fields) (T : ℝ), Development κ e μ T b f := by
  have ha0 (x : Spatial) : v (0,x) ∈ region := by rw [eq]; exact ha x
  obtain ⟨w,T,ht,htr,hw,pw,aw,G⟩ := periodic_germ hr region_open hv hp ha0
  have R : ProjectedSystem κ e μ T w := by
    intro t h x
    have H := G t h x
    have J := law t ⟨(neg_lt_zero.mpr hr).trans_le h.1,h.2.trans_lt htr⟩ x
    have d : spatialD w (t,x) = spatialD v (t,x) := by
      funext i
      simp only [spatialD,H.fderiv_eq (𝕜 := ℝ)]
    simp only [dt,d,H.eq_of_nhds,H.fderiv_eq (𝕜 := ℝ)]
    exact J
  exact ⟨_,_,R.develop hk ht hb hw pw aw (fun x =>
    (G 0 ⟨le_rfl,ht.le⟩ x).eq_of_nhds.trans (eq x))⟩

#print axioms localize
end EMKG.Full.Geometry.Charged.Jets.Hyper
