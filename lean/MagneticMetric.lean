import MagneticStart
import RateTangential

/-! Initial extrinsic curvature and the evolving spatial metric in the
fixed coordinates of the magnetic development. The mixed component has
different initial velocities at two points of the same flat slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter Physical ADM ADM.Bridge SmoothLimit
open scoped ContDiff Topology Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 24576

variable {T : ℝ} {f : Fields}

theorem magnetic_metric_rate (S : Spacetime 1 2 1 T magneticData f) (x : Spatial) :
    Bridge.secondForm f 0 1 (0,x) = -(1 + Real.sin (x 0))^2 / 2 ∧
    HasDerivAt (fun t => q (f.X (t,x)) 0 1) (-(1 + Real.sin (x 0))^2) 0 := by
  have K : magneticExample.secondForm 1 2 1 (0,x) 0 1 = -(1 + Real.sin (x 0))^2 / 2 := by
    change -(1/2:ℝ) * (raisedSine (x 0) * raisedSine (x 0)) = _
    unfold raisedSine
    ring
  have ex := S.covariant.extrinsic 0 ⟨le_rfl,S.pos.le⟩ x 0 1
  rw [initial_admK magneticExample S.eq] at ex
  refine ⟨ex.trans K,?_⟩
  let m := fun z : SpaceTime => q (f.X z) 0 1
  have sm : ContDiff ℝ ∞ m := contDiff_iff_contDiffAt.mpr fun _ => cd_q S.regular.X.contDiffAt 0 1
  have r := ADM.scalar_rate sm x
  apply r.congr_deriv
  unfold m
  rw [q_component_velocity magneticExample S.pos.le S.regular S.periodic S.eq S.law,K]
  ring

private theorem metric_slope (S : Spacetime 1 2 1 T magneticData f) (x : Spatial) :
    Tendsto (fun u => q (f.X (u,x)) 0 1 / u) (𝓝[>] 0) (𝓝 (-(1 + Real.sin (x 0))^2)) := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (magnetic_metric_rate S x).2).2
  have zero : q (f.X (0,x)) 0 1 = 0 := by
    rw [initial_flat magneticExample S.eq]
    exact Matrix.one_apply_ne (by decide)
  simpa only [slope_fun_def_field,zero,sub_zero] using h

/-- Linear separation on an entire short interval, with the time and both
spatial sites fixed independently of any lattice. -/
theorem magnetic_metric_bounds (S : Spacetime 1 2 1 T magneticData f) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ ∀ u ∈ Ioc 0 t,
      q (f.X (u,fun _ => π/2)) 0 1 < -3*u ∧
      -2*u < q (f.X (u,0)) 0 1 ∧ q (f.X (u,0)) 0 1 < -(1/2)*u := by
  have ha := metric_slope S 0
  have hb := metric_slope S (fun _ => π/2)
  have high := hb.eventually_lt (tendsto_const_nhds (x:=(-3:ℝ))) (by norm_num)
  have low := (tendsto_const_nhds (x:=(-2:ℝ))).eventually_lt ha (by norm_num)
  have top := ha.eventually_lt (tendsto_const_nhds (x:=(-(1/2):ℝ))) (by norm_num)
  obtain ⟨r,hr,b⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (high.and (low.and top))
  refine ⟨min r T,lt_min hr S.pos,min_le_right _ _,?_⟩
  intro u hu
  obtain ⟨h₁,h₂,h₃⟩ := b (show u ∈ Ioc 0 r from ⟨hu.1,hu.2.trans (min_le_left _ _)⟩)
  exact ⟨(div_lt_iff₀ hu.1).mp h₁,(lt_div_iff₀ hu.1).mp h₂,(div_lt_iff₀ hu.1).mp h₃⟩

theorem magnetic_metric_window (S : Spacetime 1 2 1 T magneticData f) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ ∀ u ∈ Ioc 0 t,
      q (f.X (u,fun _ => π/2)) 0 1 < q (f.X (u,0)) 0 1 ∧ q (f.X (u,0)) 0 1 < 0 := by
  obtain ⟨t,ht,le,b⟩ := magnetic_metric_bounds S
  refine ⟨t,ht,le,fun u hu => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := b u hu
  constructor <;> linarith only [hu.1,h₁,h₂,h₃]

#print axioms magnetic_metric_rate
#print axioms magnetic_metric_bounds
#print axioms magnetic_metric_window
end EMKG.Full.Geometry.Charged.Jets.Cauchy
