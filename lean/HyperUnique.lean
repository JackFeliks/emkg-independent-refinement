import HyperLocal
import RawSymUnique

/-! Independent uniqueness on timelike slabs without a convex chart or a grid. -/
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

theorem RawSystem.unique_slab (A : RawSystem κ e μ T v) (B : RawSystem κ e μ T w)
    (hk : κ ≠ 0) (ht : 0 ≤ T)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (pv : FieldPeriodic v) (pw : FieldPeriodic w)
    (av : ∀ t ∈ Icc 0 T, ∀ x : Spatial, v (t,x) ∈ region)
    (eq : ∀ x : Spatial, v (0,x) = w (0,x))
    (sk : ∀ x : Spatial, ∀ i j, (v (0,x)).2.2.2.2.2 i j = -(v (0,x)).2.2.2.2.2 j i) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, v (t,x) = w (t,x) := by
  obtain ⟨u,hu,pu,au,G⟩ := local_chart ht hv pv av
  have E := fun x => (G 0 ⟨le_rfl,ht⟩ x).eq_of_nhds
  apply uniqueness_extend hv.continuous hw.continuous pw av eq
  intro r hr aw x
  have H (t : ℝ) (h : t ∈ Icc 0 r) : t ∈ Icc 0 T := ⟨h.1,h.2.trans hr.2⟩
  have P : RawSystem κ e μ r u := by
    intro t h y
    have L := G t (H t h) y
    have D : spatialD u (t,y) = spatialD v (t,y) := by
      funext i
      simp only [spatialD,L.fderiv_eq (𝕜 := ℝ)]
    simp only [dt,D,L.eq_of_nhds,L.fderiv_eq (𝕜 := ℝ)]
    exact A t (H t h) y
  have Q : RawSystem κ e μ r w := fun t h => B t (H t h)
  exact (G r hr x).eq_of_nhds.symm.trans (P.unique Q hk hu hw pu pw au aw
    (fun y => (E y).trans (eq y)) (by intro y; rw [E y]; exact sk y) r ⟨hr.1,le_rfl⟩ x)

theorem hamiltonian_unique (hk : κ ≠ 0) (ht : 0 ≤ T)
    (hf : RegularFields f) (pf : PeriodicFields f) (hb : RegularFields b) (pb : PeriodicFields b)
    (eq : SliceEq f b) (L : VariationalLaw κ e μ T f) (M : VariationalLaw κ e μ T b)
    (av : ∀ t ∈ Icc 0 T, ∀ x : Spatial, f.X (t,x) ∈ admissibleConfigs) :
    ∀ t ∈ Icc 0 T, ∀ x : Spatial, fieldValue f (t,x) = fieldValue b (t,x) := by
  have pd : (q (f.X (0,0))).PosDef := (av 0 ⟨le_rfl,ht⟩ 0).1
  have qd : (q (b.X (0,0))).PosDef := by
    have X : f.X (0,0) = b.X (0,0) := congrArg (fun u => u.1.1) (eq 0)
    rwa [← X]
  have A := (raw_iff hk e μ T hf pf (ADM.metric_positive hf pd)).mpr L
  have B := (raw_iff hk e μ T hb pb (ADM.metric_positive hb qd)).mpr M
  have U := A.unique_slab B hk ht (vars_smooth e hf) (vars_smooth e hb)
    (vars_periodic e hf pf) (vars_periodic e hb pb) av (vars_slice e hf hb eq)
    (trace_skew (b:=f) (e:=e) (fun _ => rfl))
  intro t h x
  exact congrArg (fun s : State => ((s.1.1,s.2.1.1),(s.1.2.2,s.1.2.1),(s.2.2.2.2.1,s.2.2.1))) (U t h x)

#print axioms hamiltonian_unique
end EMKG.Full.Geometry.Charged.Jets.Hyper
