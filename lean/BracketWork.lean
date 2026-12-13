import BracketFrame
import StepChart

/-! A weak estimate for the actual grid Hamiltonian restricted to freely
assigned lapse and shift and zero primary momenta. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}

open PreQ
variable {u v : Phase G} {F K : Phase G → ℝ} {a b C L M : ℝ}

open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}

open Metric
theorem grad_uniform (κ e μ : ℝ) (S : Set Jet) (hc : IsCompact S)
    (hi : ∀ j ∈ S, Domain j) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S,
      ‖grad (Full.density κ e μ) x - grad (Full.density κ e μ) y‖ ≤ L*‖x-y‖ := by
  have B : LocallyLipschitzOn S (grad (Full.density κ e μ)) := by
    intro x hx
    have d : ContDiffAt ℝ 1 (grad (Full.density κ e μ)) x :=
      (Full.smooth κ e μ x (hi x hx)).fderiv_right (by norm_num)
    obtain ⟨k,s,hs,lip⟩ := d.exists_lipschitzOnWith
    exact ⟨k,s,mem_nhdsWithin_of_mem_nhds hs,lip⟩
  obtain ⟨k,lk⟩ := B.exists_lipschitzOnWith_of_compact hc
  exact ⟨k,k.coe_nonneg,fun _ i _ j => lk.norm_sub_le i j⟩

theorem grid_work (hh : h ≠ 0) (he : e ≠ 0) (κ μ : ℝ)
    (hv : ∀ x, Domain (slots (base h) (J T h) v x)) (w : Phase G) :
    fderiv ℝ (Full.H T h κ e μ) v w = work (Full.density κ e μ) (base h) (J T h) v w := by
  have d : DifferentiableAt ℝ (Full.H T h κ e μ) v :=
    (grid_smooth (n:=1) hh he κ μ hv).differentiableAt one_ne_zero
  have D := differential_line d w
  have A : HasDerivAt (fun t : ℝ => v+t • w) w 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v)
  have Z (i : G) : HasDerivAt (fun t : ℝ => Full.density κ e μ (slots (base h)
      (J T h) (v+t • w) i))
      (grad (Full.density κ e μ) (slots (base h) (J T h) v i) (J T h i w)) 0 := by
    have F := (Full.smooth κ e μ _ (hv i)).differentiableAt (by norm_num)
    exact F.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (((J T h i).hasFDerivAt.comp_hasDerivAt 0 A).const_add (base h)) (by simp [slots])
  rw [H_eq T h κ e μ hh he] at D ⊢
  exact D.unique (HasDerivAt.fun_sum fun i _ => Z i)

theorem grid_weak (hh : h ≠ 0) (he : e ≠ 0) (hl : 0 ≤ L)
    (hu : ∀ x, Domain (slots (base h) (J T h) u x))
    (hv : ∀ x, Domain (slots (base h) (J T h) v x))
    (lip : ∀ x, ‖grad (Full.density κ e μ) (slots (base h) (J T h) u x) -
        grad (Full.density κ e μ) (slots (base h) (J T h) v x)‖ ≤ L * ‖J T h x (u-v)‖) :
    weak T h (L * W T h (u-v)) (Full.H T h κ e μ) u v := by
  intro w
  rw [err,omega_sub,omega_field,omega_field,grid_work hh he κ μ hu,grid_work hh he κ μ hv,
    work,work,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, L * (‖J T h i (u-v)‖ * ‖J T h i w‖) := by
      apply sum_le_sum
      intro i _
      rw [← sub_apply,← Real.norm_eq_abs,← mul_assoc]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (lip i) (norm_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ
        (fun i => ‖J T h i (u-v)‖) (fun i => ‖J T h i w‖)) hl

theorem restricted_field (s : G → ℝ) (b : Axis → G → ℝ)
    (D : DifferentiableAt ℝ F (freeze s b u)) :
    field raiseOmega (F ∘ freeze s b) u = proj (field raiseOmega F (freeze s b u)) := by
  symm
  apply raise_unique
  intro w
  rw [← proj_pair,omega_field,(D.hasFDerivAt.comp u (freeze_diff s b u)).fderiv]
  rfl

theorem restricted_weak (s : G → ℝ) (b : Axis → G → ℝ)
    (U : DifferentiableAt ℝ F (freeze s b u)) (V : DifferentiableAt ℝ F (freeze s b v))
    (D : weak T h L F (freeze s b u) (freeze s b v)) (hl : 0 ≤ L) :
    weak T h L (F ∘ freeze s b) u v := by
  intro w
  rw [err,restricted_field s b U,restricted_field s b V,← map_sub,← proj_pair]
  exact (D _).trans (mul_le_mul_of_nonneg_left (proj_W _) hl)

#print axioms grid_weak
end EMKG.Full.Algebra
