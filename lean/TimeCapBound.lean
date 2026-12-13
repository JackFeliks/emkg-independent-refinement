import TimeCapPoint

/-! Three extra powers of spatial decay give a summable square on the
three-dimensional Fourier lattice. The resulting bound is uniform over
the full time interval and all frequency cutoffs. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory Full Full.CoupledSymbol Full.GravityEquation
  Full.PositiveStep Physical
open TimeRef
open Series
open scoped ContDiff Real
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

theorem slab_fourier_cap (s : ℕ) (T : ℝ) (f : SpaceTime → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : FieldPeriodic f) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Set.Icc 0 T,
      Cap s (sourceCoeff (fun x => f (t,x))) A := by
  obtain ⟨B,hB,point⟩ := slab_fourier_point (s+3) T f hf pf
  let R := ∑' d : Freq, ((1+‖d‖)⁻¹)^6
  have hr : 0 ≤ R := tsum_nonneg fun _ => by positivity
  refine ⟨B * Real.sqrt R,by positivity,fun t ht => ⟨by positivity,fun Ω => ?_⟩⟩
  unfold Budget
  rw [mul_pow,Real.sq_sqrt hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (series3.sum_le_tsum Ω (fun d _ => by positivity)) (sq_nonneg B))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  have aux := point t ht d
  rw [show wt (s+3) d = wt s d * (1+‖d‖)^3 by simp [wt,pow_add],
    mul_right_comm] at aux
  have g := (le_div_iff₀ (by positivity : 0 < (1+‖d‖)^3)).mpr aux
  exact (pow_le_pow_left₀ (mul_nonneg (wt_pos s d).le (norm_nonneg _)) g 2).trans_eq
    (by rw [div_eq_mul_inv,mul_pow,← inv_pow,← pow_mul])

def stateSpectrum (b : Module.Basis α ℝ State) (u : Spatial → State) (d : Freq) :
    EMKG.Uniform.Torus.Fibre α :=
  WithLp.toLp 2 fun i => sourceCoeff (fun x => b.coord i (u x)) d

theorem slab_state_cap (b : Module.Basis α ℝ State) (s : ℕ) (T : ℝ)
    (u : SpaceTime → State) (hu : ContDiff ℝ ∞ u) (pu : FieldPeriodic u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Set.Icc 0 T,
      Cap s (stateSpectrum b (fun x => u (t,x))) A := by
  choose B hb bd using fun i : α => slab_fourier_cap s T (fun z => b.coord i (u z))
    ((b.coord i).toContinuousLinearMap.contDiff.comp hu)
    (fun t x y h => congrArg (b.coord i) (pu t x y h))
  exact ⟨∑ i, B i,Finset.sum_nonneg fun i _ => hb i,fun t ht =>
    fibre_cap (a:=stateSpectrum b (fun x => u (t,x))) (B:=B) (fun i => bd i t ht)⟩

theorem tapered_project_bound (b : Module.Basis α ℝ State) (s n : ℕ)
    (u : Spatial → State) {A : ℝ} (h : Cap s (stateSpectrum b u) A) :
    ‖projectReal b n (fun d => taper n d * wt s d) u‖ ≤ A := by
  refine le_of_sq_le_sq ?_ h.1
  rw [PiLp.norm_sq_eq_of_L2]
  refine le_trans ?_ (band_size h n)
  refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have eq : projectReal b n (fun d => taper n d * wt s d) u k =
      (taper n (mode n k) * wt s (mode n k)) • stateSpectrum b u (mode n k) := by
    refine PiLp.ext fun i => ?_
    simp only [projectReal,stateSpectrum,PiLp.toLp_apply,PiLp.smul_apply,Complex.real_smul]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (taper_range n _).1 (wt_pos s _).le),mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (wt_pos s _).le (norm_nonneg _)) (taper_range n _).2

#print axioms slab_fourier_cap
#print axioms slab_state_cap
#print axioms tapered_project_bound
end EMKG.Uniform.Torus.Family
