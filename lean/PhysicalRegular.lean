import PhysicalBlocks
import JetWave

/-!
# Smooth coefficients of the physical jet Hamiltonian

The two derivatives used to extract the Hessian are partial derivatives
in the fibre. A third derivative of the joint density controls dependence
on the configuration, including all off-diagonal curvature blocks.
-/

noncomputable section
namespace EMKG.Physical

set_option maxHeartbeats 1500000 in
theorem hessian_order (n : WithTop ENat) (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X) :
    ContDiffAt ℝ n (fibreHessian κ) X := by
  let F : V × Fibre → Fibre → ℝ := fun z U => fibreDensity κ z.1 U
  have H : ContDiffAt ℝ (n + 1 + 1) (fun z : (V × Fibre) × Fibre => z) ((X, 0), 0) := contDiffAt_id
  have H₃ : ContDiffAt ℝ (n + 1 + 1) (Function.uncurry F) ((X, 0), 0) :=
    gravity_contDiffAt κ H.fst.fst H.snd.fst H.snd.snd.fst H.snd.snd.snd hd hn
  have H₂ : ContDiffAt ℝ (n + 1) (Function.uncurry
      (fun x => fderiv ℝ (fibreDensity κ x))) (X, (0 : Fibre)) :=
    ContDiffAt.fderiv (f := F) (g := fun z : V × Fibre => z.2)
      H₃ (by fun_prop) le_rfl
  exact ContDiffAt.fderiv (f := fun x => fderiv ℝ (fibreDensity κ x))
    (g := fun _ => (0 : Fibre)) H₂ contDiffAt_const le_rfl

theorem hessian_regular (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X) :
    ContDiffAt ℝ 1 (fibreHessian κ) X := hessian_order 1 κ X hd hn

theorem shift_regular (X : V) (i : I) :
    DifferentiableAt ℝ (fun x => shift x i) X :=
  (cd_shift (n := 3) (X := fun x => x) (z := X) contDiffAt_id i).differentiableAt (by norm_num)

theorem speed_regular (X : V) (hd : 0 < (q X).det) (i j : I) :
    ContDiffAt ℝ 3 (fun x => N x ^ 2 * inv x i j) X := by
  have h : ContDiffAt ℝ 3 (fun x : V => x) X := contDiffAt_id
  exact ((cd_N h).pow 2).mul (cd_inv h hd i j)


def wave (κ : ℝ) : Repair.JetVariation.Wave where
  β i X := shift X i
  A i X := (coeff κ).M i X - shift X i • ContinuousLinearMap.id ℝ V
  c i j X := N X ^ 2 * inv X i j

theorem block_regular (l r : V →L[ℝ] Fibre) (κ : ℝ) (X : V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    ContDiffAt ℝ 1 (fun x => block l r (fibreHessian κ x)) X := by
  have hb : ContDiff ℝ 1 (block l r) := by apply ContinuousLinearMap.contDiff
  exact hb.contDiffAt.comp X (hessian_regular κ X hd hn)

theorem coeff_regular (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X) :
    Repair.JetVariation.Regular (coeff κ) X where
  dK := (block_regular inP inP κ X hd hn).differentiableAt one_ne_zero
  dM i := (block_regular inP (inY i) κ X hd hn).differentiableAt one_ne_zero
  dB i j := (block_regular (inY i) (inY j) κ X hd hn).differentiableAt one_ne_zero
  dC i := (block_regular (inZ i) (inZ i) κ X hd hn).differentiableAt one_ne_zero
  symK := block_adjoint inP inP κ X hd hn
  symB i j := block_adjoint (inY i) (inY j) κ X hd hn
  symC i := block_adjoint (inZ i) (inZ i) κ X hd hn

theorem wave_gauge_regular (κ : ℝ) (X : V) (hd : 0 < (q X).det) (hn : 0 < N X) (i : I) :
    DifferentiableAt ℝ ((wave κ).A i) X :=
  ((coeff_regular κ X hd hn).dM i).sub
    ((shift_regular X i).smul (differentiableAt_const (ContinuousLinearMap.id ℝ V)))

theorem wave_metric_regular (κ : ℝ) (X : V) (hd : 0 < (q X).det) (_hn : 0 < N X) (i j : I) :
    DifferentiableAt ℝ ((wave κ).c i j) X :=
  (speed_regular X hd i j).differentiableAt (by norm_num)

theorem wave_split (κ : ℝ) (X : V) (i : I) :
    (coeff κ).M i X = (wave κ).β i X • ContinuousLinearMap.id ℝ V + (wave κ).A i X := by
  simp only [wave]
  abel

theorem q_symmetric (X : V) : (q X).transpose = q X := by
  ext i j
  simp only [Matrix.transpose_apply, q, Matrix.of_apply, index]
  by_cases h : i = j
  · subst j
    rfl
  · simp only [h, Ne.symm h, if_false, add_comm j.val i.val]

theorem wave_symmetric (κ : ℝ) (X : V) (i j : I) :
    (wave κ).c i j X = (wave κ).c j i X := by
  have he : ((q X)⁻¹).transpose = (q X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, q_symmetric]
  have hi := congrArg (fun M : Mat => M j i) he
  exact congrArg (fun y => N X ^ 2 * y) hi


/-- Simultaneous value, differential and Lipschitz bounds for a finite
family of scalar coefficient functions on a compact convex chart. -/
structure ChartControl {J : Type*} (f : J → V → ℝ) (S : Set V) (C : ℝ) : Prop where
  one : 1 ≤ C
  value : ∀ i x, x ∈ S → |f i x| ≤ C
  derivative : ∀ i x, x ∈ S → ‖fderiv ℝ (f i) x‖ ≤ C
  difference : ∀ i x, x ∈ S → ∀ y, y ∈ S → |f i x - f i y| ≤ C * ‖x - y‖

theorem chart_control {J : Type*} [Finite J] (f : J → V → ℝ) (S : Set V)
    (hc : IsCompact S) (hv : Convex ℝ S) (h : ∀ i x, x ∈ S → ContDiffAt ℝ 3 (f i) x) :
    ∃ C, ChartControl f S C := by
  choose A hA using fun i => hc.exists_bound_of_continuousOn
    (show ContinuousOn (f i) S from fun x hx => (h i x hx).continuousAt.continuousWithinAt)
  choose B hB using fun i => hc.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ (f i)) S from fun x hx =>
      ((h i x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  choose D hD using fun i => ContDiffOn.exists_lipschitzOnWith
    (show ContDiffOn ℝ 3 (f i) S from fun x hx => (h i x hx).contDiffWithinAt)
    (by norm_num) hv hc
  obtain ⟨C,hC⟩ := Finite.exists_le (fun i => max (A i) (max (B i) (D i : ℝ)))
  refine ⟨max 1 C, ⟨le_max_left _ _, ?_, ?_, ?_⟩⟩
  · intro i x hx
    rw [← Real.norm_eq_abs]
    exact (hA i x hx).trans (((le_max_left _ _).trans (hC i)).trans (le_max_right _ _))
  · intro i x hx
    exact (hB i x hx).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans
      (hC i)).trans (le_max_right _ _))
  · intro i x hx y hy
    rw [← Real.norm_eq_abs]
    exact ((hD i).norm_sub_le hx hy).trans (mul_le_mul_of_nonneg_right
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (hC i)).trans
        (le_max_right _ _)) (norm_nonneg _))

def waveEntries (κ : ℝ) : (I × I) ⊕ I → V → ℝ
  | .inl (i,j) => (wave κ).c i j
  | .inr i => (wave κ).β i

theorem wave_chart_control (κ : ℝ) (S : Set V) (hc : IsCompact S) (hv : Convex ℝ S)
    (hd : ∀ x ∈ S, 0 < (q x).det) : ∃ C, ChartControl (waveEntries κ) S C := by
  apply chart_control _ _ hc hv
  rintro (⟨i,j⟩|i) x hx
  · exact speed_regular x (hd x hx) i j
  · exact cd_shift (X := fun x => x) contDiffAt_id i

variable {G : Type*} (T : I → Equiv.Perm G) (a : ℝ)

theorem compatible_edge_le (X : G → V) (x : G) (i : I) (B : ℝ)
    (hy : ‖Repair.JetVariation.Y T a X x i‖ ≤ B)
    (hz : ‖Repair.JetVariation.Z T a X x i‖ ≤ B) :
    |a| * ‖X (T i x) - X x‖ ≤ B := by
  have he : a • (X (T i x) - X x) =
      (1/2 : ℝ) • (Repair.JetVariation.Y T a X x i + Repair.JetVariation.Z T a X x i) := by
    unfold Repair.JetVariation.Y Repair.JetVariation.Z Repair.JetVariation.d Repair.JetVariation.r
    module
  rw [← Real.norm_eq_abs, ← norm_smul, he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith [norm_add_le (Repair.JetVariation.Y T a X x i) (Repair.JetVariation.Z T a X x i)]


/-- Mesh-independent bounds for the coefficients of the wave energy.
Here B bounds compatible first differences and the actual Hamiltonian
velocity. No smallness of the spacing is needed. -/
theorem wave_bounds (κ : ℝ) (Q P : ℝ → G → V) (t : ℝ) (S : Set V) (C B : ℝ)
    (h : ChartControl (waveEntries κ) S C) (hB : 1 ≤ B)
    (hx : ∀ b, Q t b ∈ S)
    (hy : ∀ x i, ‖Repair.JetVariation.Y T a (Q t) x i‖ ≤ B)
    (hz : ∀ x i, ‖Repair.JetVariation.Z T a (Q t) x i‖ ≤ B)
    (hw : ∀ x, ‖Repair.JetVariation.xdot T a (coeff κ) (Q t) (P t) x‖ ≤ B) :
    Repair.Wave.Bounds T a (Repair.JetVariation.metricField (wave κ) (Q t))
      (Repair.JetVariation.metricRate T a (coeff κ) (wave κ) Q P t)
      (Repair.JetVariation.shiftField (wave κ) (Q t)) (C * B + 2 * (C * B) ^ 2) := by
  have hc : 0 ≤ C := zero_le_one.trans h.one
  have hcb : C ≤ C * B := le_mul_of_one_le_right hc hB
  have hs (j : (I × I) ⊕ I) (i : I) (x : G) :
      |a * (waveEntries κ j (Q t (T i x)) - waveEntries κ j (Q t x))| ≤ C * B := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (h.difference j _ (hx (T i x)) _ (hx x))
      (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (compatible_edge_le T a (Q t) x i B (hy x i) (hz x i)) hc
  apply Repair.Wave.Bounds.of_differences T a _ _ _ (h.one.trans hcb)
  · intro i j
    funext x
    exact wave_symmetric κ (Q t x) i j
  · intro i j x
    exact (h.value (.inl (i,j)) _ (hx x)).trans hcb
  · intro i j x
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (waveEntries κ (.inl (i,j))) (Q t x)).le_opNorm _).trans
      (mul_le_mul (h.derivative (.inl (i,j)) _ (hx x)) (hw x) (norm_nonneg _) hc)
  · intro i x
    exact (h.value (.inr i) _ (hx x)).trans hcb
  · exact fun i j k x => hs (.inl (i,j)) k x
  · exact fun i x => hs (.inr i) i x

/-- An independent velocity bound follows on the product of the
configuration chart and the two bounded fibre slots used by velocity. -/
theorem uniform_velocity (κ : ℝ) (S : Set V) (hc : IsCompact S)
    (hd : ∀ X ∈ S, 0 < (q X).det) (hn : ∀ X ∈ S, 0 < N X) (R : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ R ≤ B ∧ ∀ X ∈ S, ∀ P : V, ‖P‖ ≤ R → ∀ Y : I → V,
      (∀ i, ‖Y i‖ ≤ R) → ‖Repair.JetVariation.velocity (coeff κ) X P Y‖ ≤ B := by
  let F : V × V × (I → V) → V := fun z =>
    Repair.JetVariation.velocity (coeff κ) z.1 z.2.1 z.2.2
  let U := S ×ˢ (Metric.closedBall (0 : V) R ×ˢ Metric.closedBall (0 : I → V) R)
  have hcU : IsCompact U := hc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hf : ContinuousOn F U := by
    intro z hz
    have hr := coeff_regular κ z.1 (hd z.1 hz.1) (hn z.1 hz.1)
    have h : DifferentiableAt ℝ (fun x : V × V × (I → V) => x) z := differentiableAt_id
    suffices DifferentiableAt ℝ F z from this.continuousAt.continuousWithinAt
    refine ((hr.dK.comp z h.fst).clm_apply h.snd.fst).add ?_
    apply DifferentiableAt.fun_sum
    intro i _
    exact ((hr.dM i).comp z h.fst).clm_apply (differentiableAt_pi.mp h.snd.snd i)
  obtain ⟨C,hC⟩ := hcU.exists_bound_of_continuousOn hf
  refine ⟨max 1 (max R C), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro X hx P hp Y hy
  have hz : (X,P,Y) ∈ U := by
    exact ⟨hx, by simpa [Metric.mem_closedBall] using hp,
      by simpa [Metric.mem_closedBall] using (pi_norm_le_iff_of_nonempty Y).mpr hy⟩
  exact (hC (X,P,Y) hz).trans ((le_max_right _ _).trans (le_max_right _ _))

#print axioms uniform_velocity
#print axioms hessian_regular
#print axioms coeff_regular
#print axioms wave_gauge_regular
#print axioms wave_metric_regular
#print axioms wave_chart_control
#print axioms wave_bounds
end EMKG.Physical
