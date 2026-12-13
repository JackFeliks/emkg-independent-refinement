import RawDecode
import RawMatter
import RawSymSystem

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

theorem trace_compatible (hv : ContDiff ℝ ∞ v) (hb : RegularFields b)
    (eq : ∀ x : Spatial, v (0,x) = vars e b (0,x)) (x : Spatial) :
    YOk v (0,x) ∧ WOk e v (0,x) ∧ BOk v (0,x) := by
  have E := spatial_trace hv (vars_smooth e hb) eq x
  have D := decode_spatial (vars_smooth e hb) (0,x)
  refine ⟨fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · rw [eq,E]
    exact vars_YOk e hb _ i
  · rw [eq,E,← (D i).2.1]
    rfl
  · rw [eq,E,E,← (D i).2.2,← (D j).2.2]
    rfl

theorem trace_skew (eq : ∀ x : Spatial, v (0,x) = vars e b (0,x)) (x : Spatial)
    (i j : Axis) : (v (0,x)).2.2.2.2.2 i j = -(v (0,x)).2.2.2.2.2 j i := by
  rw [eq]
  exact (neg_sub _ _).symm

theorem RawSystem.congr_slab (R : RawSystem κ e μ T v) (ht : 0 < T)
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (h : ∀ t ∈ Icc 0 T, ∀ x, w (t,x) = v (t,x)) : RawSystem κ e μ T w := by
  intro t H x
  have C : IsClosed {s : ℝ | dt w (s,x) = dt v (s,x)} :=
    isClosed_eq ((smooth_dt hw).continuous.comp (continuous_id.prodMk continuous_const))
      ((smooth_dt hv).continuous.comp (continuous_id.prodMk continuous_const))
  have D : Ioo (0:ℝ) T ⊆ {s : ℝ | dt w (s,x) = dt v (s,x)} := by
    intro s hs
    have L : w =ᶠ[𝓝 (s,x)] v := by
      have P : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (s,x)) (𝓝 s) :=
        continuous_fst.continuousAt
      filter_upwards [P (isOpen_Ioo.mem_nhds hs)] with z hz
      exact h z.1 (Ioo_subset_Icc_self hz) z.2
    exact congrArg (fun M : SpaceTime →L[ℝ] State => M timeAxis) (L.fderiv_eq (𝕜 := ℝ))
  have A : dt w (t,x) = dt v (t,x) := closure_minimal D C
    (show t ∈ closure (Ioo 0 T) by rwa [closure_Ioo ht.ne])
  rw [A,h t H x,funext (spatial_trace hw hv (h t H) x),R t H x]

theorem decode_development (hk : κ ≠ 0) (ht : 0 < T) (hb : RegularFields b)
    (hv : ContDiff ℝ ∞ v) (p : FieldPeriodic v)
    (hq : ∀ z, (q (v z).1.1).PosDef) (hn : ∀ z, 0 < N (v z).1.1)
    (eq : ∀ x : Spatial, v (0,x) = vars e b (0,x)) (A : RawSystem κ e μ T v)
    (Y : ∀ t ∈ Icc 0 T, ∀ x, YOk v (t,x)) :
    Development κ e μ T b (decode v) := by
  have hd := fun z => (hq z).det_pos
  have hf := decode_regular hv hd hn
  have hp := decode_periodic p
  have D := trace_compatible hv hb eq
  have M := A.matter hv hd hn Y (fun x => (D x).2.1) (fun x => (D x).2.2)
  refine ⟨ht,hf,hp,decode_trace e eq,(raw_iff hk e μ T hf hp hq).mp ?_⟩
  exact A.congr_slab ht hv (vars_smooth e hf) (fun t H x =>
    decode_compatible hv (Y t H x) (M t H x).1 (M t H x).2)

#print axioms decode_development
end EMKG.Full.Geometry.Charged.Jets.Hyper
