import PhysicalRegular
import Mathlib

/-!
# Recovering the canonical momentum from the positive wave variables

The complementary Hessian in one coordinate direction gives a left
inverse of the kinetic operator after division by the diagonal wave speed.
Both matrices are self-adjoint in the orthonormal gravitational coordinates.
The inverse is evaluated on independent local slots, with no spatial
differences or grid-dependent constants in the reconstruction.
-/

noncomputable section
namespace EMKG.Physical
open Repair.JetVariation (Match reduced)
open scoped RealInnerProductSpace
set_option maxHeartbeats 950000

abbrev ReducedData := V × V × (I → V)

def gaugeTerm (κ : ℝ) (z : ReducedData) : V :=
  ∑ i, (wave κ).A i z.1 (z.2.2 i)

def recover (κ : ℝ) (z : ReducedData) : V :=
  ((wave κ).c 0 0 z.1)⁻¹ • (coeff κ).C 0 z.1 (z.2.1 - gaugeTerm κ z)

def reduceData (κ : ℝ) (z : ReducedData) : V :=
  reduced (coeff κ) (wave κ) z.1 z.2.1 z.2.2

theorem diagonal_speed_pos (κ : ℝ) (X : V) (hp : (q X).PosDef) (hn : 0 < N X) (i : I) :
    0 < (wave κ).c i i X :=
  mul_pos (pow_pos hn _) (hp.inv.diag_pos (i := i))

/-- The order of the two matrices is reversed by taking the adjoint
of the restoring identity. -/
theorem left_repair (κ : ℝ) (X P : V) (hd : 0 < (q X).det) (hn : 0 < N X)
    (symbols : Match (coeff κ) (wave κ) X) (i : I) :
    (coeff κ).C i X ((coeff κ).K X P) = (wave κ).c i i X • P := by
  have hr := coeff_regular κ X hd hn
  apply ext_inner_right ℝ
  intro v
  rw [← hr.symC i, ContinuousLinearMap.adjoint_inner_left, ← hr.symK,
    ContinuousLinearMap.adjoint_inner_left, symbols.repair, real_inner_smul_left,
    real_inner_smul_right]

theorem recover_reduced (κ : ℝ) (X P : V) (Y : I → V)
    (hp : (q X).PosDef) (hn : 0 < N X) (symbols : Match (coeff κ) (wave κ) X) :
    recover κ (X, reduced (coeff κ) (wave κ) X P Y, Y) = P := by
  simp only [recover, gaugeTerm, reduced, add_sub_cancel_right]
  rw [left_repair κ X P hp.det_pos hn symbols, inv_smul_smul₀ (diagonal_speed_pos κ X hp hn 0).ne']

private theorem extraction_order (n : WithTop ENat) (κ : ℝ) (l r : V →L[ℝ] Fibre)
    (X : V) (hd : 0 < (q X).det) (hn : 0 < N X) :
    ContDiffAt ℝ n (fun x => block l r (fibreHessian κ x)) X := by
  have hb : ContDiff ℝ n (block l r) := by apply ContinuousLinearMap.contDiff
  exact hb.contDiffAt.comp X (hessian_order n κ X hd hn)

theorem gaugeTerm_order (n : WithTop ENat) (κ : ℝ) (z : ReducedData)
    (hd : 0 < (q z.1).det) (hn : 0 < N z.1) :
    ContDiffAt ℝ n (gaugeTerm κ) z := by
  have h : ContDiffAt ℝ n (fun x : ReducedData => x) z := contDiffAt_id
  unfold gaugeTerm
  apply ContDiffAt.sum
  intro i _
  have hm : ContDiffAt ℝ n ((coeff κ).M i) z.1 :=
    extraction_order n κ inP (inY i) z.1 hd hn
  exact ((hm.comp z h.fst).sub ((cd_shift h.fst i).fun_smul
    (contDiffAt_const (c := ContinuousLinearMap.id ℝ V)))).clm_apply
    (contDiffAt_pi.mp h.snd.snd i)

theorem reduceData_order (n : WithTop ENat) (κ : ℝ) (z : ReducedData)
    (hd : 0 < (q z.1).det) (hn : 0 < N z.1) :
    ContDiffAt ℝ n (reduceData κ) z := by
  have h : ContDiffAt ℝ n (fun x : ReducedData => x) z := contDiffAt_id
  have hk : ContDiffAt ℝ n (coeff κ).K z.1 :=
    extraction_order n κ inP inP z.1 hd hn
  exact ((hk.comp z h.fst).clm_apply h.snd.fst).add (gaugeTerm_order n κ z hd hn)

theorem recover_order (n : WithTop ENat) (κ : ℝ) (z : ReducedData)
    (hp : (q z.1).PosDef) (hn : 0 < N z.1) :
    ContDiffAt ℝ n (recover κ) z := by
  have h : ContDiffAt ℝ n (fun x : ReducedData => x) z := contDiffAt_id
  have hC : ContDiffAt ℝ n ((coeff κ).C 0) z.1 :=
    extraction_order n κ (inZ 0) (inZ 0) z.1 hp.det_pos hn
  have hc : ContDiffAt ℝ n (fun x : ReducedData => (wave κ).c 0 0 x.1) z :=
    ((cd_N h.fst).pow 2).mul (cd_inv h.fst hp.det_pos 0 0)
  exact (hc.inv (diagonal_speed_pos κ z.1 hp hn 0).ne').fun_smul
    ((hC.comp z h.fst).clm_apply (h.snd.fst.sub (gaugeTerm_order n κ z hp.det_pos hn)))

theorem uniform_reduced (κ : ℝ) (S : Set V) (R : ℝ) (hc : IsCompact S)
    (hp : ∀ X ∈ S, (q X).PosDef) (hn : ∀ X ∈ S, 0 < N X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X ∈ S, ∀ P : V, ‖P‖ ≤ R → ∀ Y : I → V,
      (∀ i, ‖Y i‖ ≤ R) → ‖reduced (coeff κ) (wave κ) X P Y‖ ≤ B := by
  let U := S ×ˢ (Metric.closedBall (0 : V) R ×ˢ Metric.closedBall (0 : I → V) R)
  have hcU : IsCompact U := hc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hs : ContinuousOn (reduceData κ) U := fun z hz =>
    (reduceData_order 1 κ z (hp _ hz.1).det_pos (hn _ hz.1)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hcU.exists_bound_of_continuousOn hs
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro X hx P hP Y hY
  have hz : (X,P,Y) ∈ U := by
    exact ⟨hx, by simpa [Metric.mem_closedBall] using hP,
      by simpa [Metric.mem_closedBall] using (pi_norm_le_iff_of_nonempty Y).mpr hY⟩
  exact (hB (X,P,Y) hz).trans (le_max_right _ _)


private theorem triple_difference (X X' W W' : V) (Y Y' : I → V) :
    ‖(X,W,Y) - (X',W',Y')‖ ≤ ‖X-X'‖ + ‖W-W'‖ + ‖Y-Y'‖ := by
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  have hx := norm_nonneg (X-X')
  have hw := norm_nonneg (W-W')
  have hy := norm_nonneg (Y-Y')
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- One reconstruction constant for all states satisfying the chart
and fibre bounds. The interpolating segment is taken between the two
independent triples (X,W,Y), without imposing a constraint on its interior. -/
theorem uniform_recovery (κ : ℝ) (S : Set V) (R : ℝ) (hc : IsCompact S)
    (hv : Convex ℝ S) (hp : ∀ X ∈ S, (q X).PosDef) (hn : ∀ X ∈ S, 0 < N X)
    (symbols : ∀ X ∈ S, Match (coeff κ) (wave κ) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X X' P P' : V) (Y Y' : I → V), X ∈ S → X' ∈ S →
      ‖P‖ ≤ R → ‖P'‖ ≤ R → (∀ i, ‖Y i‖ ≤ R) → (∀ i, ‖Y' i‖ ≤ R) →
      ‖P-P'‖ ≤ C * (‖X-X'‖ +
        ‖reduced (coeff κ) (wave κ) X P Y - reduced (coeff κ) (wave κ) X' P' Y'‖ +
        ‖Y-Y'‖) := by
  obtain ⟨B,_,hB⟩ := uniform_reduced κ S R hc hp hn
  let U := S ×ˢ (Metric.closedBall (0 : V) B ×ˢ Metric.closedBall (0 : I → V) R)
  have hcU : IsCompact U := hc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hvU : Convex ℝ U := hv.prod ((convex_closedBall _ _).prod (convex_closedBall _ _))
  have hs : ContDiffOn ℝ 1 (recover κ) U := fun z hz =>
    (recover_order 1 κ z (hp _ hz.1) (hn _ hz.1)).contDiffWithinAt
  obtain ⟨C,hC⟩ := hs.exists_lipschitzOnWith one_ne_zero hvU hcU
  have mem (X P : V) (Y : I → V) (hx : X ∈ S) (hP : ‖P‖ ≤ R) (hY : ∀ i, ‖Y i‖ ≤ R) :
      (X, reduced (coeff κ) (wave κ) X P Y, Y) ∈ U := by
    refine ⟨hx, ?_, ?_⟩
    · simpa [Metric.mem_closedBall] using hB X hx P hP Y hY
    · simpa [Metric.mem_closedBall] using (pi_norm_le_iff_of_nonempty Y).mpr hY
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro X X' P P' Y Y' hx hx' hP hP' hY hY'
  have he := hC.norm_sub_le (mem X P Y hx hP hY) (mem X' P' Y' hx' hP' hY')
  rw [recover_reduced κ X P Y (hp X hx) (hn X hx) (symbols X hx),
    recover_reduced κ X' P' Y' (hp X' hx') (hn X' hx') (symbols X' hx')] at he
  exact he.trans (mul_le_mul_of_nonneg_left (triple_difference _ _ _ _ _ _) C.coe_nonneg)

#print axioms left_repair
#print axioms recover_reduced
#print axioms recover_order
#print axioms uniform_reduced
#print axioms uniform_recovery
end EMKG.Physical
