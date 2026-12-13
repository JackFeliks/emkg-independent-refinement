import RateMatter

/-! Initial matter and spatial-gradient rates on an actual variational
development. Mixed derivatives are computed from the velocity trace. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ScalarVariation Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

private theorem initial_mixed_rate {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {u v : SpaceTime → U} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (H : ∀ x : Spatial, dt u (0,x) = v (0,x)) (x : Spatial) (i : Axis) :
    HasDerivAt (fun t => spatialD u (t,x) i) (spatialD v (0,x) i) 0 := by
  rw [← spatial_trace (smooth_dt hu) hv H]
  change HasDerivAt (fun t => dx u i (t,x)) (dx (dt u) i (0,x)) 0
  rw [← dt_dx hu]
  exact ((smooth_dx hu i).differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x))

private theorem scalar_momentum_deriv (d : MagneticData) (x : Spatial) (i : Axis) :
    spatialD (d.fields 1 2 1).p (0,x) i =
    (deriv d.P (x 0)*(if i=0 then 1 else 0),
      -(deriv (deriv d.B) (x 0)*(if i=0 then 1 else 0))/2) := by
  have H := Gowdy.line_derivative (d.regular 1 2 1).p (0,x) (direction i)
  have D {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) :
      HasDerivAt (fun r : ℝ => g ((((0:ℝ),x)+r • direction i).2 0))
        (deriv g (x 0)*(if i=0 then 1 else 0)) 0 := by
    rw [← show spatialD (fun z : SpaceTime => g (z.2 0)) (0,x) i =
       deriv g (x 0)*(if i=0 then 1 else 0) from SpatialData.axis_deriv h _ _]
    exact Gowdy.line_derivative (h.comp (by fun_prop :
      ContDiff ℝ ∞ (fun w : SpaceTime => w.2 0))) (0,x) (direction i)
  exact H.unique ((D d.smoothP).prodMk ((D (contDiff_infty_iff_deriv.mp d.smoothB).2).neg.div_const 2))

variable (d : MagneticData) {T : ℝ} {f : Fields} (ht : 0 ≤ T) (hf : RegularFields f)
  (hp : PeriodicFields f) (eq : SliceEq f (d.fields 1 2 1))
  (law : VariationalLaw 1 2 1 T f) (x : Spatial)
include ht hf hp eq law

private theorem initial_flow : timeField f (0,x) = flow 1 2 1 (d.fields 1 2 1) (0,x) :=
  ((variational_iff 1 2 1 f hf hp T).mp law 0 ⟨le_rfl,ht⟩ x).trans
    (euler_trace 1 2 1 hf (d.regular 1 2 1) eq x)

theorem matter_E_rate (i : Axis) :
    HasDerivAt (fun t => f.E i (t,x))
      (if i=1 then deriv (deriv d.L) (x 0) - 4*d.L (x 0) else 0) 0 := by
  apply (hasDerivAt_pi.mp (field_value_derivative hf x 0).snd.snd.fst i).congr_deriv
  rw [initial_flow d ht hf hp eq law x,(matter_velocity d (0,x)).2.2.1]
  fin_cases i <;> rfl

theorem matter_p_rate :
    HasDerivAt (fun t => f.p (t,x)) (-(4*d.L (x 0)^2+1),0) 0 := by
  apply (show HasDerivAt (fun t => f.p (t,x)) (timeField f (0,x)).2.2.2 0 from
    (field_value_derivative hf x 0).snd.snd.snd).congr_deriv
  rw [initial_flow d ht hf hp eq law x]
  exact (matter_velocity d (0,x)).2.2.2

theorem matter_phi_rate :
    HasDerivAt (fun t => f.φ (t,x)) (d.P (x 0),-deriv d.B (x 0)/2) 0 := by
  apply (show HasDerivAt (fun t => f.φ (t,x)) (timeField f (0,x)).2.1.2 0 from
    (field_value_derivative hf x 0).snd.fst.snd).congr_deriv
  rw [initial_flow d ht hf hp eq law x]
  exact (matter_velocity d (0,x)).2.1

theorem matter_A_rate (i : Axis) :
    HasDerivAt (fun t => f.A i (t,x)) (if i=0 then d.B (x 0) else 0) 0 := by
  apply (hasDerivAt_pi.mp (field_value_derivative hf x 0).snd.fst.fst i).congr_deriv
  rw [initial_flow d ht hf hp eq law x,(matter_velocity d (0,x)).1]
  fin_cases i <;> rfl

theorem matter_curl_rate (i j : Axis) :
    HasDerivAt (fun t => spatialD (f.A j) (t,x) i - spatialD (f.A i) (t,x) j) 0 0 := by
  have D (a b : Axis) : HasDerivAt (fun t => spatialD (f.A b) (t,x) a)
      (if b=0 ∧ a=0 then deriv d.B (x 0) else 0) 0 := by
    have H (y) : dt (f.A b) (0,y) = (d.fields 1 2 1).E b (0,y) :=
      (hasDerivAt_pi.mp (field_value_derivative hf y 0).snd.fst.fst b).unique
        (matter_A_rate d ht hf hp eq law y b)
    apply (initial_mixed_rate (hf.A b) ((d.regular 1 2 1).E b) H x a).congr_deriv
    by_cases h : b=0
    · simpa [MagneticData.fields,SpatialData.fields,h] using SpatialData.axis_deriv d.smoothB (0,x) a
    · simp [MagneticData.fields,SpatialData.fields,h,spatialD]
  apply ((D i j).fun_sub (D j i)).congr_deriv
  simp [and_comm]

theorem matter_grad_rate (i : Axis) :
    HasDerivAt (fun t => chargedD 2 (f.A i (t,x)) (f.φ (t,x)) (spatialD f.φ (t,x) i))
      (if i=0 then (deriv d.P (x 0), 2*d.B (x 0)-deriv (deriv d.B) (x 0)/2)
       else if i=1 then (d.L (x 0)*deriv d.B (x 0),2*d.L (x 0)*d.P (x 0)) else 0) 0 := by
  have H (y) : dt f.φ (0,y) = (d.fields 1 2 1).p (0,y) :=
    (show HasDerivAt (fun t => f.φ (t,y)) (dt f.φ (0,y)) 0 from
      (field_value_derivative hf y 0).snd.fst.snd).unique (matter_phi_rate d ht hf hp eq law y)
  have D := initial_mixed_rate hf.φ (d.regular 1 2 1).p H x i
  rw [scalar_momentum_deriv] at D
  have a0 : f.A i (0,x) = if i=1 then d.L (x 0) else 0 := congrArg (fun u => u.2.1.1 i) (eq x)
  have f0 : f.φ (0,x) = (1,0) := congrArg (fun u => u.2.1.2) (eq x)
  have A := (matter_A_rate d ht hf hp eq law x i).const_mul 2
  have F := matter_phi_rate d ht hf hp eq law x
  have D₁ : HasDerivAt (fun t => (spatialD f.φ (t,x) i).1)
      (deriv d.P (x 0)*(if i=0 then 1 else 0)) 0 := D.fst
  have D₂ : HasDerivAt (fun t => (spatialD f.φ (t,x) i).2)
      (-(deriv (deriv d.B) (x 0)*(if i=0 then 1 else 0))/2) 0 := D.snd
  apply ((D₁.fun_sub (A.fun_mul F.snd)).prodMk
    (D₂.fun_add (A.fun_mul F.fst))).congr_deriv
  simp only [a0,f0]
  fin_cases i <;> ext <;> simp (config := {decide := true}) <;> ring

#print axioms matter_curl_rate
#print axioms matter_grad_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
