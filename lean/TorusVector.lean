import TorusProduct

/-! A finite complex fibre with its real Hilbert structure. Every
coordinate has its own scalar L² representative. All finite component
identities hold simultaneously outside one null set. -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

abbrev Fibre (α : Type) := EuclideanSpace ℂ α

variable {α : Type} [Fintype α]

def component (u : Ambient (Fibre α)) (i : α) : Ambient ℂ :=
  ⟨fun n => u n i, by
    refine memℓp_gen' (C:=‖u‖^2) ?_
    intro Ω
    norm_cast
    refine (Finset.sum_le_sum (g:=fun n => ‖u n‖^2) fun n _ =>
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (u n) i) 2).trans ?_
    exact ((iso u).summable.sum_le_tsum Ω (fun n _ => sq_nonneg _)).trans_eq (iso u).tsum_eq⟩

theorem component_apply (u : Ambient (Fibre α)) (i : α) (n : Freq) :
    component u i n = u n i := rfl

def field (u : Ambient (Fibre α)) (i : α) : Space := synthesis (component u i)

def realSynthesis : Ambient ℂ ≃ₗᵢ[ℝ] Space :=
  { synthesis.toLinearEquiv.restrictScalars ℝ with norm_map' := synthesis.norm_map }

theorem scalar_inner (u v : Ambient ℂ) :
    inner ℝ u v = ∫ x, inner ℝ (synthesis u x) (synthesis v x) ∂μ := by
  exact (realSynthesis.inner_map_map u v).symm.trans (L2.inner_def _ _)

theorem vector_inner (u v : Ambient (Fibre α)) :
    inner ℝ u v = ∫ x, ∑ i, inner ℝ (field u i x) (field v i x) ∂μ := by
  have sm : HasSum (fun n => ∑ i, inner ℝ (component u i n) (component v i n))
      (∑ i, inner ℝ (component u i) (component v i)) :=
    hasSum_sum fun i _ => lp.hasSum_inner (𝕜:=ℝ) (component u i) (component v i)
  have st : HasSum (fun n => inner ℝ (u n) (v n))
      (∑ i, inner ℝ (component u i) (component v i)) :=
    sm.congr_fun fun n => PiLp.inner_apply (𝕜:=ℝ) _ _
  rw [(lp.hasSum_inner (𝕜:=ℝ) u v).unique st, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => scalar_inner _ _
  · exact fun i _ => L2.integrable_inner (𝕜:=ℝ) (field u i) (field v i)

theorem vector_norm (u : Ambient (Fibre α)) :
    ‖u‖^2 = ∫ x, ∑ i, ‖field u i x‖^2 ∂μ := by
  simpa only [real_inner_self_eq_norm_sq] using vector_inner u u

variable {M : Freq → Fibre α →L[ℝ] Fibre α} {A : Freq → α → α → ℂ}
  {u v : Ambient (Fibre α)}

private theorem output_component (entries : ∀ n z i, M n z i = ∑ j, A n i j * z j)
    (hv : ∀ n, HasSum (fun j => M (n-j) (u j)) (v n)) (i : α) (n : Freq) :
    HasSum (fun j => ∑ k, A (n-j) i k * component u k j) (component v i n) := by
  let L : Fibre α →L[ℝ] ℂ := PiLp.proj 2 (fun _ : α => ℂ) i
  exact (L.hasSum (hv n)).congr_fun fun j => (entries (n-j) (u j) i).symm

theorem vector_action (ha : ∀ i j, Summable (fun n => ‖A n i j‖))
    (entries : ∀ n z i, M n z i = ∑ j, A n i j * z j)
    (hv : ∀ n, HasSum (fun j => M (n-j) (u j)) (v n)) :
    ∀ᵐ x ∂μ, ∀ i, field v i x = ∑ j, kernel (fun n => A n i j) x * field u j x := by
  refine ae_all_iff.mpr fun i => ?_
  choose T _ ht et using fun j => scalar_convolution (a:=fun n => A n i j) (ha i j)
  let w := fun j => T j (component u j)
  have eq : component v i = ∑ j, w j := by
    apply lp.ext
    funext n
    rw [lp.coeFn_sum,Finset.sum_apply]
    apply (output_component entries hv i n).unique
    exact hasSum_sum fun j _ => ht j (component u j) n
  have fp : field v i = ∑ j, synthesis (w j) := by rw [field,eq,map_sum]
  have allj : ∀ᵐ x ∂μ, ∀ j, synthesis (w j) x = kernel (fun n => A n i j) x * field u j x :=
    ae_all_iff.mpr (fun j => et j (component u j))
  filter_upwards [allj,Lp.coeFn_fun_finsetSum Finset.univ (fun j => synthesis (w j))] with x hx hsum
  rw [fp,hsum]
  exact Finset.sum_congr rfl fun j _ => hx j

#print axioms component_apply
#print axioms scalar_inner
#print axioms vector_inner
#print axioms vector_norm
#print axioms vector_action

end EMKG.Uniform.Torus
