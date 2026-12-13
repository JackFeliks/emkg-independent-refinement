import PhysicalRegular
import Frame

/-! Exact change from the ten orthonormal canonical coordinates in the
Hamiltonian to a symmetric tensor, a lapse and a shift. -/
noncomputable section
namespace EMKG.Physical
open Matrix
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000

structure Fits (F : Repair.Frame.Chart) (X : V) : Prop where
  metric : Repair.Frame.metric F = q X
  lapse : F.N = N X

theorem Fits.pos {F : Repair.Frame.Chart} {X : V} (hf : Fits F X) : 0 < N X :=
  hf.lapse ▸ F.pos

theorem Fits.inverse {F : Repair.Frame.Chart} {X : V} (hf : Fits F X) :
    Repair.Frame.inverseMetric F = (q X)⁻¹ := by
  rw [← hf.metric]
  exact (Matrix.inv_eq_right_inv (Repair.Frame.metric_inverse F)).symm

theorem fits_exists (X : V) (hp : (q X).PosDef) (hn : 0 < N X) :
    ∃ F : Repair.Frame.Chart, Fits F X := by
  obtain ⟨F,h₁,h₂⟩ := Repair.Frame.chart_exists hp hn
  exact ⟨F,h₁,h₂⟩

def jet (u : V) := Repair.Frame.pack (q u) (N u) (shift u)

theorem tensor_jet (u : V) : Repair.Frame.tensor (jet u) = q u :=
  Repair.Frame.tensor_pack (q_symmetric u) _ _

theorem shift_jet (u : V) : Repair.Frame.shift (jet u) = shift u :=
  Repair.Frame.shift_pack _ _ _

theorem lapse_jet (u : V) : (jet u).n = N u := rfl

def iform (F : Repair.Frame.Chart) (κ : ℝ) (X u v : V) :=
  Repair.Frame.inverseForm F (vol X) κ (jet u) (jet v)

theorem jet_formula (u : V) :
    jet u = ⟨u 0, u 1, u 2, u 3 / Real.sqrt 2, u 4 / Real.sqrt 2,
      u 5 / Real.sqrt 2, u 6, u 7, u 8, u 9⟩ := by
  apply Repair.Gravity.Jet.ext <;> first | rfl | exact div_one _

theorem jet_add (u v : V) : jet (u+v) = Repair.Gravity.add (jet u) (jet v) := by
  simp only [jet_formula, PiLp.add_apply, add_div, Repair.Gravity.add]

theorem jet_smul (t : ℝ) (u : V) : jet (t • u) = Repair.Gravity.scale t (jet u) := by
  simp only [jet_formula, PiLp.smul_apply, smul_eq_mul, Repair.Gravity.scale, mul_div_assoc]

theorem jet_surjective : Function.Surjective jet := by
  intro z
  let v : V := WithLp.toLp 2 ![z.xx,z.yy,z.zz,z.xy * Real.sqrt 2,z.xz * Real.sqrt 2,
    z.yz * Real.sqrt 2,z.n,z.u,z.v,z.w]
  refine ⟨v, ?_⟩
  rw [jet_formula]
  apply Repair.Gravity.Jet.ext <;> first | rfl | exact mul_div_cancel_right₀ _ (by positivity : Real.sqrt 2 ≠ 0)

private theorem off_pair (a b : ℝ) : 2 * (a / Real.sqrt 2 * (b / Real.sqrt 2)) = a*b := by
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem pair_jet (u v : V) : Repair.Gravity.pair (jet u) (jet v) = ⟪u,v⟫ := by
  rw [jet_formula, jet_formula, PiLp.inner_apply]
  simp only [Repair.Gravity.pair, mul_add, off_pair, Fin.sum_univ_succ, RCLike.inner_apply,
    conj_trivial]
  change _ = v 0 * u 0 + (v 1 * u 1 + (v 2 * u 2 + (v 3 * u 3 + (v 4 * u 4 + (v 5 * u 5 + (v 6 * u 6 + (v 7 * u 7 + (v 8 * u 8 + (v 9 * u 9 + (0))))))))))
  ring

#print axioms pair_jet
#print axioms jet_surjective
end EMKG.Physical
