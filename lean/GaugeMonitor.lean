import GaugeClosure
/-! A scalar continuation criterion. Analyticity of the monitor alone
on the time interval suffices. For smooth solutions all its jets vanish at the initial time. -/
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


theorem monitor_all (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x)) (k : ℕ) :
    iteratedDeriv k (monitor f) 0 = 0 := by
  have P := (full_constraint_jets hk he ht hf hp law G init).2 (k+1)
  have U := πN_smooth hf
  have V := πB_smooth hf
  have ZF {u : Scalar} (hu : ContDiff ℝ ∞ u) (h : Flat (k+1) u) : Z (k+1) u := by
    refine ⟨hu,contDiff_const,?_,False.elim⟩
    intro i hi x
    rw [scalar_zero_D]
    exact h i hi x
  have R : Driver f (squares (πN f) (πB f)) :=
    .add (.add (.add (.mul U .normal) (.mul (V 0) (.tangential 0)))
      (.mul (V 1) (.tangential 1))) (.mul (V 2) (.tangential 2))
  rw [monitor,spatialIntegral_iterated (squares_smooth U V)]
  exact integral_zero_slice ((R.zero_of (ZF U P.1) (fun i => ZF (V i) (P.2 i))).flat k
    (Nat.lt_succ_self _))

theorem monitor_slice (hf : RegularFields f) (hp : PeriodicFields f) (t : ℝ)
    (h : monitor f t = 0) (x : Spatial) : primaryZero f (t,x) := by
  have P : FieldPeriodic (squares (πN f) (πB f)) := by
    intro a v w r
    simp only [squares,πN,πB,hp.P a v w r]
  exact (squares_zero _ _ _).mp (periodic_integral_zero
    (squares_smooth (πN_smooth hf) (πB_smooth hf)).continuous P
    (squares_nonneg _ _) t h x)

theorem driver_slice (hf : RegularFields f) {t : ℝ} (h : ∀ x, primaryZero f (t,x))
    {u : Scalar} (R : Driver f u) :
    ContDiff ℝ ∞ u ∧ ∀ x, u (t,x) = 0 := by
  induction R with
  | zero => exact ⟨contDiff_const,fun _ => rfl⟩
  | normal => exact ⟨πN_smooth hf,fun x => (h x).1⟩
  | tangential i => exact ⟨πB_smooth hf i,fun x => (h x).2 i⟩
  | add _ _ u v => exact ⟨u.1.add v.1,fun x => by simp only [u.2 x,v.2 x,zero_add]⟩
  | mul a _ u => exact ⟨a.mul u.1,fun x => by simp only [u.2 x,mul_zero]⟩
  | spatial i _ u =>
    refine ⟨smooth_dx u.1 i,fun x => ?_⟩
    rw [dx,spatial_trace u.1 (hg:=contDiff_const (c:=(0:ℝ))) u.2]
    simp [spatialD]

theorem monitor_slab (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0) (h : ∀ t ∈ Icc 0 T, monitor f t = 0) :
    ConstraintsOn κ e μ T f := by
  have P t a := monitor_slice hf hp t (h t a)
  have N0 := vanishes_all_orders ht (πN_smooth hf) (fun t a x => (P t a x).1)
  have B0 i := vanishes_all_orders ht (πB_smooth hf i) (fun t a x => (P t a x).2 i)
  apply constraints_on_of_pointwise ht hf
  intro t a x
  have E := instant_of_law he hf hp law G t a
  refine ⟨⟨?_,fun i => ?_⟩,P t a x,(E x).2⟩
  · obtain ⟨r,R,D⟩ := lapse_mod_driver (e:=e) (μ:=μ) hk hf
    have H0 : dt (πN f) (t,x) = 0 := N0 1 t a x
    simp only [D t E x,(driver_slice hf (P t a) R).2 x,add_zero,H] at H0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp H0).resolve_left (by norm_num))).resolve_left
      (div_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos.mpr (hf.det (t,x))).ne') hk)
  · obtain ⟨r,R,D⟩ := shift_mod_driver (e:=e) (μ:=μ) hk hf i
    have M0 : dt (πB f i) (t,x) = 0 := B0 i 1 t a x
    simp only [D t E x,(driver_slice hf (P t a) R).2 x,add_zero,M] at M0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp M0).resolve_left (by norm_num))).resolve_left
      (div_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hf.det (t,x))).ne') hk)

theorem monitor_continuation (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x))
    (A : AnalyticOnNhd ℝ (monitor f) (Icc 0 T)) : ConstraintsOn κ e μ T f :=
  monitor_slab hk he ht hf hp law G
    (fun _ a => analytic_flat_zero isPreconnected_Icc ⟨le_rfl,ht.le⟩ A
      (monitor_all hk he ht hf hp law G init) a)

#print axioms monitor_all
#print axioms monitor_continuation

end ADM

end EMKG.Full.Geometry.Charged.Jets
