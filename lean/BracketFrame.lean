import BracketTransfer
import QuantumGrid
import GaugeProjection
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}

open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}


theorem proj_idem (v : V) : metricPart (metricPart v) = metricPart v := by
  change packInitial (q (packInitial (q v,0,0)),0,0) = packInitial (q v,0,0)
  rw [q_packInitial _ (q_symmetric _)]

theorem proj_norm (v : V) : ‖metricPart v‖ ≤ ‖v‖ := by
  have E := real_inner_le_norm (metricPart v) v
  have I : ⟪metricPart v,v⟫ = ‖metricPart v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,metric_adjoint,proj_idem]
  rw [I,pow_two] at E
  rcases (norm_nonneg (metricPart v)).eq_or_lt with h'|h'
  · rw [← h']; exact norm_nonneg _
  exact le_of_mul_le_mul_left E h'

def proj : Phase G →L[ℝ] Phase G := bounded {
  toFun := fun v => ((fun x => metricPart (v.1.1 x),fun x => metricPart (v.1.2 x)),v.2)
  map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]; rfl
  map_smul' := by
    intro r x
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> funext i
    · exact map_smul metricPart r (x.1.1 i)
    · exact map_smul metricPart r (x.1.2 i) }

theorem proj_pair (a b : Phase G) : omega a (proj b) = omega (proj a) b := by
  unfold omega
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg₂ (· - ·) (metric_adjoint _ _) (metric_adjoint _ _)

theorem proj_jet (y : Phase G) (x : G) : ‖J T h x (proj y)‖ ≤ ‖J T h x y‖ := by
  let g := observeG T h x y.1
  have E : observeG T h x (proj y).1 =
      (metricPart g.1,metricPart g.2.1,fun i => metricPart (g.2.2.1 i),
        fun i => metricPart (g.2.2.2 i)) := by
    change ((metricPart (y.1.1 x)),metricPart (y.1.2 x),
      fun i => (2*h)⁻¹ • (metricPart (y.1.1 (T i x)) - metricPart (y.1.1 ((T i).symm x))),
      fun i => (2*h)⁻¹ • (metricPart (y.1.1 (T i x)) + metricPart (y.1.1 ((T i).symm x)) -
        (2:ℝ) • metricPart (y.1.1 x))) = _
    simp only [g,observeG,LinearMap.coe_mk,AddHom.coe_mk,map_smul,map_add,map_sub]
  have C (u : Axis → V) : ‖fun i => metricPart (u i)‖ ≤ ‖u‖ :=
    (pi_norm_le_iff_of_nonempty _).mpr fun i => (proj_norm _).trans (norm_le_pi_norm u i)
  change ‖((0:ℝ),observeG T h x (proj y).1,MatterLift.extract T h x y.2)‖ ≤
    ‖((0:ℝ),g,MatterLift.extract T h x y.2)‖
  rw [E]
  simp only [Prod.norm_def]
  exact max_le_max le_rfl (max_le_max (max_le_max (proj_norm _)
    (max_le_max (proj_norm _) (max_le_max (C _) (C _)))) le_rfl)

theorem proj_W (v : Phase G) : W T h (proj v) ≤ W T h v :=
  Real.sqrt_le_sqrt (sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (proj_jet v x) 2)

def freeze (s : G → ℝ) (b : Axis → G → ℝ) (y : Phase G) : Phase G :=
  proj y + ((fun x => packInitial (0,s x,fun i => b i x),0),0)

theorem freeze_sub (s : G → ℝ) (b : Axis → G → ℝ) (u v : Phase G) :
    freeze s b u - freeze s b v = proj (u-v) := by
  rw [freeze,freeze,add_sub_add_right_eq_sub,map_sub]

theorem freeze_diff (s : G → ℝ) (b : Axis → G → ℝ) (u : Phase G) :
    HasFDerivAt (freeze s b) proj u :=
  proj.hasFDerivAt.add_const _

def smear (s : Scalar) (b : Axis → Scalar) (n : ℕ) (t : ℝ) :=
  freeze (fun x => s (t,location n x)) (fun i x => b i (t,location n x))

theorem smear_sample (s : Scalar) (b : Axis → Scalar) (f : Fields) (n : ℕ) (t : ℝ) :
    smear s b n t (samplePhase f n t) = samplePhase (frame f s b) n t := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext x
    exact (pack_split _ _ _).symm
  · exact add_zero _
  · exact add_zero _

#print axioms proj_W
end EMKG.Full.Algebra
