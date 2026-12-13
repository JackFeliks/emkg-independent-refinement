import LongitudinalEvolution
import GaugeObstruction
import EvolvingChart

/-! Four-dimensional vacuum initial fields and the evolving longitudinal
metric/shift built from the inverse harmonic-coordinate construction. -/
noncomputable section
namespace EMKG.Full.Geometry.Longitudinal
open Set Physical
open scoped Matrix ContDiff Real
set_option maxHeartbeats 1500000

def project (z : SpaceTime) : ℝ × ℝ := (z.1,z.2 0)
def metric (s : ℝ) : Mat := Matrix.diagonal fun i => if i=0 then s^2 else 1
def beta (v : ℝ) : Spatial := fun i => if i=0 then v else 0
def config (s v : ℝ) : V := packInitial (metric s,1,beta v)

namespace Seed
variable (d : Seed)
def length (z : SpaceTime) := d.m (project z)
def drift (z : SpaceTime) := d.b (project z)
def X (z : SpaceTime) : V := config (d.length z) (d.drift z)
def fields : Fields := ⟨d.X,0,0,0,0,0⟩

theorem length_smooth : ContDiff ℝ ∞ d.length := d.m_smooth.comp (by unfold project; fun_prop)
theorem drift_smooth : ContDiff ℝ ∞ d.drift := d.b_smooth.comp (by unfold project; fun_prop)
theorem length_periodic : FieldPeriodic d.length := by
  intro t x y h
  obtain ⟨n,hn⟩ := h 0
  change d.m (t,x 0) = d.m (t,y 0)
  rw [hn,← zsmul_eq_mul]
  exact ((d.m_wind t).zsmul n) (y 0)
theorem drift_periodic : FieldPeriodic d.drift := by
  intro t x y h
  obtain ⟨n,hn⟩ := h 0
  change d.b (t,x 0) = d.b (t,y 0)
  rw [hn,← zsmul_eq_mul]
  exact ((d.b_wind t).zsmul n) (y 0)

@[simp] theorem q_X (z : SpaceTime) : q (d.X z) = metric (d.length z) :=
  q_packInitial _ (Matrix.diagonal_transpose _) _ _
@[simp] theorem lapse_X (z : SpaceTime) : N (d.X z) = 1 := rfl
@[simp] theorem shift_X (z : SpaceTime) : shift (d.X z) = beta (d.drift z) := shift_packInitial _ _ _
theorem X_smooth : ContDiff ℝ ∞ d.X := by
  change ContDiff ℝ ∞ (packInitial ∘ (fun z => (metric (d.length z),1,beta (d.drift z))))
  apply packInitial.contDiff.comp
  apply ContDiff.prodMk _ (contDiff_const.prodMk _)
  · apply contDiff_pi.mpr; intro i; apply contDiff_pi.mpr; intro j
    simp only [metric,Matrix.diagonal_apply]
    split_ifs <;> first | exact contDiff_const | exact d.length_smooth.pow 2
  · apply contDiff_pi.mpr
    intro i
    unfold beta
    split_ifs <;> first | exact contDiff_const | exact d.drift_smooth

theorem metric_positive (z : SpaceTime) : (q (d.X z)).PosDef := by
  rw [d.q_X]
  apply Matrix.PosDef.diagonal
  intro i
  split_ifs <;> first | exact sq_pos_of_pos (d.m_pos _ _) | norm_num

theorem fields_regular : RegularFields d.fields :=
  ⟨d.X_smooth,contDiff_const,fun _ => contDiff_const,contDiff_const,fun _ => contDiff_const,
    contDiff_const,fun z => (d.metric_positive z).det_pos,fun _ => zero_lt_one⟩
theorem fields_periodic : PeriodicFields d.fields := by
  refine ⟨?_,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩
  intro t x y h
  exact congrArg₂ config (d.length_periodic t x y h) (d.drift_periodic t x y h)

theorem timelike_X (z : SpaceTime) : Timelike (d.X z) := by
  simp only [Timelike,d.shift_X,d.q_X,d.lapse_X,one_pow]
  simpa [length,drift,project,metric,beta,Matrix.mulVec,dotProduct,Fin.sum_univ_three,pow_two,mul_assoc,mul_left_comm,mul_comm]
    using d.timelike z.1 (z.2 0)

theorem shift_initial (x : Spatial) : shift (d.X (0,x))=0 := by
  rw [d.shift_X]
  funext i
  simp [beta,drift,project,d.b_zero]

/-- Pullback line element in the two active coordinates, using the
actual derivatives of the inverse proper coordinate Y. -/
theorem metric_pullback (t x h k : ℝ) :
    -h^2 + (deriv (fun s => d.Y (s,x)) t * h + deriv (fun s => d.Y (t,s)) x * k)^2 =
      -h^2 + (d.m (t,x))^2*(k+d.b (t,x)*h)^2 := by
  rw [(d.Y_space t x).deriv,(d.Y_time t x).deriv]
  ring

/-- The nonconstant longitudinal component of twice the second fundamental
form in ADM coordinates is zero. The transverse entries are constant. -/
theorem extrinsic_zero (t x : ℝ) :
    deriv (fun s => d.m (s,x)^2) t -
      (d.b (t,x)*deriv (fun s => d.m (t,s)^2) x + 2*d.m (t,x)^2*deriv (fun s => d.b (t,s)) x) = 0 := by
  have T : DifferentiableAt ℝ (fun s => d.m (s,x)) t :=
    (d.m_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
  have S : DifferentiableAt ℝ (fun s => d.m (t,s)) x :=
    (d.m_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  have T' := (T.hasDerivAt.pow 2).deriv
  have S' := (S.hasDerivAt.pow 2).deriv
  change deriv (fun s => d.m (s,x)^2) t = _ at T'
  change deriv (fun s => d.m (t,s)^2) x = _ at S'
  rw [T',S',d.metric_evolution]
  ring
end Seed

def exampleProper (x : ℝ) := 2*x+1-Real.cos x
theorem exampleProper_derivative (x : ℝ) : HasDerivAt exampleProper (GaugeExample.factor x) x := by
  have H := (((hasDerivAt_id' x).const_mul 2).add_const 1).sub (Real.hasDerivAt_cos x)
  apply H.congr_deriv
  unfold GaugeExample.factor
  ring

def sineSeed : Seed where
  F := exampleProper
  smooth := by unfold exampleProper; fun_prop
  lo := 1
  hi := 3
  lo_pos := zero_lt_one
  lower x := by rw [(exampleProper_derivative x).deriv]; unfold GaugeExample.factor; linarith [Real.neg_one_le_sin x]
  upper x := by rw [(exampleProper_derivative x).deriv]; unfold GaugeExample.factor; linarith [Real.sin_le_one x]
  roll := 4*Real.pi
  winding x := by simp [exampleProper,Real.cos_add_two_pi]; ring

theorem example_initial_config (x : Spatial) : sineSeed.fields.X (0,x)=GaugeExample.config (0,x) := by
  change config (sineSeed.m (0,x 0)) (sineSeed.b (0,x 0)) = _
  rw [Seed.m_zero,Seed.b_zero]
  have F : deriv sineSeed.F (x 0) = GaugeExample.factor (x 0) := (exampleProper_derivative _).deriv
  rw [F]
  have bz : beta 0 = 0 := by funext i; simp [beta]
  simp [config,GaugeExample.config,GaugeExample.metric,metric,bz]

theorem example_shift_acceleration : HasDerivAt (fun t => shift (sineSeed.fields.X (t,0)) 0) (1/8) 0 := by
  have F : deriv sineSeed.F = GaugeExample.factor := funext fun _ => (exampleProper_derivative _).deriv
  have dg : HasDerivAt GaugeExample.factor (Real.cos 0) 0 := (Real.hasDerivAt_sin _).const_add 2
  have D := sineSeed.initial_acceleration 0
  rw [F,dg.deriv] at D
  change HasDerivAt (fun t => shift (sineSeed.X (t,0)) 0) _ _
  simp only [Seed.shift_X,beta,if_true,Seed.drift,project,Pi.zero_apply]
  norm_num [GaugeExample.factor] at D
  exact D

#print axioms example_initial_config
#print axioms example_shift_acceleration
end EMKG.Full.Geometry.Longitudinal
