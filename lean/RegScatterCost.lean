import RegScatterObs

/-! Local mixed differences and the summed squared estimate. Enlargements
of the stencil are applied to the quadratic budget only. -/
noncomputable section
namespace EMKG.Full.Selector.Stencil
open Relative Length
open Repair.Midpoint.Gauge (Shifts turn)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {x : G}
variable {h M L : ℝ} {z : Phase G} {g : G → OJet}

structure Mixed (T : Shifts G) (h L : ℝ) (z : Phase G) (g : G → OJet) : Prop where
  size : ∀ i, ‖g i‖ ≤ L*h*‖J T h i z‖
  inc : ∀ j i, ‖g (T j i) - g i‖ ≤ L*h*(‖J T h (T j i) z - J T h i z‖ +
      h*(‖J T h (T j i) z‖ + ‖J T h i z‖))

theorem Mixed.good (hh : 0 < h) (hL : 0 ≤ L) (hg : Mixed T h L z g)
    (hu : Around T (fun y => budget T h z y ≤ M) x) :
    Good T h g (3*L*Real.sqrt M) x := by
  have nrm (i) (hi : budget T h z i ≤ M) : h * ‖J T h i z‖ ≤ Real.sqrt M := by
    refine Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right ?_).trans hi)
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have inc (j i) (hi : budget T h z i ≤ M) (hj : budget T h z (T j i) ≤ M) :
      ‖g (T j i) - g i‖ ≤ 3*L*Real.sqrt M*h := by
    have d : ‖J T h (T j i) z - J T h i z‖ ≤ Real.sqrt M := by
      apply Real.le_sqrt_of_sq_le
      exact (Finset.single_le_sum (f := fun a => ‖J T h (T a i) z - J T h i z‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        ((le_add_of_nonneg_left (sq_nonneg _)).trans hi)
    refine (hg.inc j i).trans ?_
    rw [mul_add h,show 3*L*Real.sqrt M*h =
      L*h*(Real.sqrt M+(Real.sqrt M + Real.sqrt M)) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add d (add_le_add (nrm _ hj) (nrm _ hi)))
      (mul_nonneg hL hh.le)
  constructor
  · refine (hg.size x).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (nrm _ hu.1) hL).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · intro σ j
    cases σ
    · have hback : budget T h z (T j ((T j).symm x)) ≤ M := by
        rw [Equiv.apply_symm_apply]
        exact hu.1
      rw [norm_sub_rev]
      simpa only [turn, Bool.false_eq_true, if_false, Equiv.apply_symm_apply] using inc j ((T j).symm x) (hu.2 false j) hback
    · exact inc j x hu.1 (hu.2 true j)

def cost (T : Shifts G) (h : ℝ) (z : Phase G) (x : G) :=
  pad T (pad T (pad T (budget T h z))) x

theorem cost_pos (T : Shifts G) (h : ℝ) (z : Phase G) (x : G) :
    0 ≤ cost T h z x :=
  pad_pos T (pad_pos T (pad_pos T (budget_pos T h z))) x

theorem Mixed.velocity (hh : 0 < h) (hL : 0 ≤ L) (hg : Mixed T h L z g)
    (σ : Bool) (x : G) :
    ‖J T h x (fromSites (scatter T h σ g))‖ ≤
      6*(10*(3*L*Real.sqrt (cost T h z x))) := by
  have hr := budget_pos T h z
  have p := pad_pos T hr
  have q := pad_pos T p
  apply scatter_observed σ hh (by positivity)
  have bd : pad T (pad T (pad T (budget T h z))) x ≤ cost T h z x := le_rfl
  exact (pad_local q bd).mono fun _ h₁ =>
    (pad_local p h₁).mono fun _ h₂ => hg.good hh hL (pad_local hr h₂)

theorem cost_mass {a : Phase G} (L : ℝ)
    (bd : ∀ i, ‖J T h i a‖ ≤ 6*(10*(3*L*Real.sqrt (cost T h z i)))) :
    defectSq T h a ≤ ((180*L)^2 * 7^3) * ∑ i, budget T h z i := by
  have step (i : G) : ‖J T h i a‖^2 ≤ (180*L)^2 * cost T h z i := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (bd i) 2).trans_eq ?_
    rw [show 6*(10*(3*L*Real.sqrt (cost T h z i))) =
      (180*L)*Real.sqrt (cost T h z i) by ring,mul_pow,Real.sq_sqrt (cost_pos _ _ _ _)]
  refine (Finset.sum_le_sum (fun i _ => step i)).trans_eq ?_
  rw [← Finset.mul_sum]
  unfold cost
  rw [pad_sum,pad_sum,pad_sum]
  ring

#print axioms Mixed.velocity
#print axioms cost_mass
end EMKG.Full.Selector.Stencil
