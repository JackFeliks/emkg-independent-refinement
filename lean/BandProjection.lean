import Young

/-! Canonical maps between a finite frequency window and the entire
three-dimensional square-summable sequence space. Distinct indices are
used only for retraction, isometry and the lifted cutoff identity. -/
noncomputable section
namespace EMKG.Uniform.Projection
open Finset TimeRef
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Ambient (H : Type) [NormedAddCommGroup H] := lp (fun _ : Freq => H) 2

variable {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (x : ι → Freq)

def out : Ambient H →ₗ[ℝ] Freq → H where
  toFun v n := v n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extend : Modes ι H →L[ℝ] Ambient H :=
  ∑ i, (lp.singleContinuousLinearMap ℝ (fun _ : Freq => H) 2 (x i)).comp
    (PiLp.proj 2 (fun _ : ι => H) i)

def restrict : Ambient H →L[ℝ] Modes ι H :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => lp.evalCLM ℝ (fun _ : Freq => H) 2 (x i))

omit [Fintype ι] in
theorem restrict_apply (v : Ambient H) (i : ι) :
    restrict x v i = v (x i) := rfl

theorem extend_eq (z : Modes ι H) :
    extend x z = ∑ i, lp.single (E:=fun _ : Freq => H) 2 (x i) (z i) := by
  rw [extend,_root_.sum_apply]
  rfl

theorem adj (v : Ambient H) (z : Modes ι H) :
    inner ℝ (restrict x v) z = inner ℝ v (extend x z) := by
  rw [PiLp.inner_apply,extend_eq,inner_sum]
  exact sum_congr rfl fun i _ => (lp.inner_single_right (𝕜:=ℝ) (x i) (z i) v).symm

theorem iso (v : Ambient H) : HasSum (fun n => ‖out v n‖^2) (‖v‖^2) := by
  change HasSum (fun n => ‖v n‖^2) (‖v‖^2)
  simpa only [real_inner_self_eq_norm_sq] using lp.hasSum_inner (𝕜:=ℝ) v v

theorem away (z : Modes ι H) {n : Freq} (hn : n ∉ Set.range x) : extend x z n = 0 := by
  rw [extend_eq,lp.coeFn_sum,Finset.sum_apply]
  exact sum_eq_zero fun j _ => lp.single_apply_ne (E:=fun _ : Freq => H) 2 (x j) (z j)
    (fun h => hn ⟨j,h.symm⟩)

theorem at_mode (hx : Function.Injective x) (z : Modes ι H) (i : ι) :
    extend x z (x i) = z i := by
  rw [extend_eq,lp.coeFn_sum,Finset.sum_apply,sum_eq_single i]
  · exact lp.single_apply_self (E:=fun _ : Freq => H) 2 (x i) (z i)
  · intro j _ hji
    exact lp.single_apply_ne (E:=fun _ : Freq => H) 2 (x j) (z j) (hx.ne (Ne.symm hji))
  · simp

theorem retract (hx : Function.Injective x) (z : Modes ι H) : restrict x (extend x z) = z := by
  ext i
  exact at_mode x hx z i

theorem norm_extend (hx : Function.Injective x) (z : Modes ι H) : ‖extend x z‖ = ‖z‖ := by
  have eq := adj x (extend x z) z
  rw [retract x hx,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq.symm

theorem incl (hx : Function.Injective x) (z : Modes ι H) : ‖extend x z‖ ≤ ‖z‖ :=
  (norm_extend x hx z).le

theorem lifted (hx : Function.Injective x) (J : Modes ι H →L[ℝ] Modes ι H)
    (χ : Freq → ℝ) (diag : ∀ z i, J z i = χ (x i) • z i)
    (outside : ∀ n, n ∉ Set.range x → χ n = 0) (v : Ambient H) (n : Freq) :
    out (extend x (J (restrict x v))) n = χ n • out v n := by
  change extend x (J (restrict x v)) n = χ n • v n
  by_cases hn : n ∈ Set.range x
  · obtain ⟨i,rfl⟩ := hn
    rw [at_mode x hx,diag,restrict_apply]
  rw [away x _ hn,outside _ hn,zero_smul]


/-- A real diagonal filter and the three Fourier derivatives.
The fibre rotation R encodes multiplication by the imaginary unit. -/
def J (χ : Freq → ℝ) : Modes ι H →L[ℝ] Modes ι H :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => χ (x i) • (PiLp.proj 2 (fun _ : ι => H) i))

def D (R : H →L[ℝ] H) (a : Fin 3) : Modes ι H →L[ℝ] Modes ι H :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ((x i a : ℤ) : ℝ) •
      R.comp (PiLp.proj 2 (fun _ : ι => H) i))

omit [Fintype ι] in
theorem cut (χ : Freq → ℝ) (z : Modes ι H) (i : ι) : J x χ z i = χ (x i) • z i := rfl

omit [Fintype ι] in
theorem diag (R : H →L[ℝ] H) (a : Fin 3) (z : Modes ι H) (i : ι) :
    D x R a z i = ((x i a : ℤ) : ℝ) • R (z i) := rfl

theorem lift_J (hx : Function.Injective x) (χ : Freq → ℝ)
    (outside : ∀ n, n ∉ Set.range x → χ n = 0) (v : Ambient H) (n : Freq) :
    out (extend x (J x χ (restrict x v))) n = χ n • out v n :=
  lifted x hx (J x χ) χ (cut x χ) outside v n

#print axioms cut
#print axioms diag
#print axioms lift_J
#print axioms adj
#print axioms iso
#print axioms retract
#print axioms incl
#print axioms lifted
end EMKG.Uniform.Projection
