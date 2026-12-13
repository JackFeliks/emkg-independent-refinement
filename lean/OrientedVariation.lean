import OrientedGradient

/-! Directional derivative of the finite Hamiltonian as the arithmetic
mean of the two oriented first variations. Reversing the signed step
preserves the centred derivative and negates the repair slot. -/
noncomputable section
namespace EMKG.Full
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {G : Type} (T : Shifts G) (h κ e μ : ℝ)

/-- The oriented observation is linear along every phase-space line. -/
theorem oObs_line (σ : Bool) (x : G) (y w : Phase G) (r : ℝ) :
    oObs T h σ x (y + r • w) = oObs T h σ x y + r • oObs T h σ x w := by
  refine Prod.ext ?_ ?_
  · change observeG (turn T σ) (step h σ) x (y.1 + r • w.1) = _
    rw [map_add, map_smul]
    rfl
  · have hm : MatterLift.extract T h x (y.2 + r • w.2) =
        MatterLift.extract T h x y.2 + r • MatterLift.extract T h x w.2 := by
      rw [map_add, map_smul]
    cases σ
    · exact congrArg (fun z : MatterLift.Slots => (z.1, z.2.2)) hm
    · exact congrArg (fun z : MatterLift.Slots => (z.1, z.2.1)) hm

private def gravValue (κ : ℝ) (g : GJet) := gravity κ g.1 g.2.1 g.2.2.1 g.2.2.2

private theorem turn_gravity (σ : Bool) (x : G) (y : Grav G) :
    gravValue κ (observeG (turn T σ) (step h σ) x y) = gravValue κ (observeG T h x y) := by
  cases σ with
  | true => rfl
  | false =>
    have hy : (observeG (turn T false) (step h false) x y).2.2.1 =
        (observeG T h x y).2.2.1 := by
      funext i
      simp only [observeG, LinearMap.coe_mk, AddHom.coe_mk, step, turn,
        Bool.false_eq_true, if_false, Equiv.symm_symm, mul_neg, inv_neg]
      module
    have hz : (observeG (turn T false) (step h false) x y).2.2.2 =
        (-1 : ℝ) • (observeG T h x y).2.2.2 := by
      funext i
      simp only [observeG, LinearMap.coe_mk, AddHom.coe_mk, step, turn, Pi.smul_apply,
        Bool.false_eq_true, if_false, Equiv.symm_symm, mul_neg, inv_neg]
      module
    unfold gravValue
    rw [hy, hz]
    change gravity κ (y.1 x) (y.2 x) _ _ = gravity κ (y.1 x) (y.2 x) _ _
    unfold gravity
    rw [repair_scale]
    ring

private theorem local_oriented (σ : Bool) (x : G) (y : Phase G) :
    oDensity κ e μ (step h σ) (oObs T h σ x y) =
      gravValue κ (observeG T h x y.1) +
        MatterLift.orientedEnergy e μ (step h σ) (q (y.1.1 x)) (inv (y.1.1 x))
          (vol (y.1.1 x)) (N (y.1.1 x)) (shift (y.1.1 x))
          (y.2.1.2 x) (y.2.2.2 x) (MatterLift.signed T h σ x y.2) := by
  rw [← turn_gravity T h κ σ x y.1]
  rfl

variable [Fintype G]

def orientedSum (σ : Bool) (y : Phase G) : ℝ :=
  ∑ x, oDensity κ e μ (step h σ) (oObs T h σ x y)

def orientedWork (σ : Bool) (y w : Phase G) : ℝ :=
  ∑ x, odot (oGrad κ e μ (step h σ) (oObs T h σ x y)) (oObs T h σ x w)

private theorem split_mean (a b c : ℝ) : a + (b+c)/2 = (a+b+(a+c))/2 := by ring

theorem H_oriented (hh : h ≠ 0) (he : e ≠ 0) (y : Phase G) :
    H T h κ e μ y = (orientedSum T h κ e μ true y + orientedSum T h κ e μ false y) / 2 := by
  rw [H_eq T h κ e μ hh he, orientedSum, orientedSum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [slots_eq, local_oriented, local_oriented]
  exact split_mean _ _ _

private theorem line_change {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → ℝ) (a b : A) (hf : DifferentiableAt ℝ f a) :
    HasDerivAt (fun r : ℝ => f (a + r • b)) (fderiv ℝ f a b) 0 := by
  have ht : HasDerivAt (fun r : ℝ => a + r • b) b 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)

private theorem oDensity_line (κ e μ s : ℝ) (j w : OJet)
    (hd : 0 < (q j.1.1).det) (hn : 0 < N j.1.1) :
    HasDerivAt (fun r : ℝ => oDensity κ e μ s (j + r • w))
      (odot (oGrad κ e μ s j) w) 0 := by
  rw [oGrad_pair]
  exact line_change (oDensity κ e μ s) j w
    ((oDensity_smooth κ e μ s j hd hn).differentiableAt (by norm_num))

theorem orientedSum_deriv (σ : Bool) (y w : Phase G)
    (hd : ∀ x, 0 < (q (y.1.1 x)).det) (hn : ∀ x, 0 < N (y.1.1 x)) :
    HasDerivAt (fun r : ℝ => orientedSum T h κ e μ σ (y + r • w))
      (orientedWork T h κ e μ σ y w) 0 := by
  unfold orientedSum orientedWork
  apply HasDerivAt.fun_sum
  intro x _
  simp only [oObs_line]
  exact oDensity_line κ e μ (step h σ) (oObs T h σ x y) (oObs T h σ x w) (hd x) (hn x)

/-- The actual directional derivative of the finite coupled Hamiltonian. -/
theorem oriented_variation (hh : h ≠ 0) (he : e ≠ 0) (y w : Phase G)
    (hd : ∀ x, 0 < (q (y.1.1 x)).det) (hn : ∀ x, 0 < N (y.1.1 x)) :
    HasDerivAt (fun r : ℝ => H T h κ e μ (y + r • w))
      ((orientedWork T h κ e μ true y w + orientedWork T h κ e μ false y w) / 2) 0 := by
  simp only [H_oriented T h κ e μ hh he]
  exact ((orientedSum_deriv T h κ e μ true y w hd hn).fun_add
    (orientedSum_deriv T h κ e μ false y w hd hn)).div_const 2

#print axioms H_oriented
#print axioms orientedSum_deriv
#print axioms oriented_variation
end EMKG.Full
