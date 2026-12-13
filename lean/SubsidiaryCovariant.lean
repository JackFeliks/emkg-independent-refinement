import Subsidiary

/-! Raising and lowering the divergence of a symmetric tensor density.
The Levi-Civita connection enters through the Christoffel formula of the
first kind. The trace term in the undensitized divergence is supplied by
the logarithmic derivative of the positive volume density. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open Set
open scoped Matrix
set_option maxHeartbeats 1300000
abbrev Connection := Index → Index → Index → Field

def axisVector : Index → SpaceTime
  | none => timeAxis
  | some i => direction i

theorem coordD_fderiv (μ : Index) {f : Field} (hf : Differentiable ℝ f) (z : SpaceTime) :
    coordD μ f z = fderiv ℝ f z (axisVector μ) := by
  obtain ⟨t,x⟩ := z
  cases μ with
  | none =>
    have h : HasDerivAt (fun s : ℝ => (s,x)) timeAxis t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact ((hf _).hasFDerivAt.comp_hasDerivAt t h).deriv
  | some i =>
    let L : Spatial →L[ℝ] SpaceTime := (0 : Spatial →L[ℝ] ℝ).prod (.id ℝ Spatial)
    have h : HasFDerivAt (fun y : Spatial => (t,y)) L x :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    change fderiv ℝ (f ∘ fun y => (t,y)) x _ = _
    rw [((hf _).hasFDerivAt.comp x h).fderiv]
    rfl

theorem coordD_product {f g : Field} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (μ : Index) (z : SpaceTime) :
    coordD μ (fun y => f y * g y) z = coordD μ f z * g z + f z * coordD μ g z := by
  change coordD μ (f * g) z = _
  rw [coordD_fderiv μ (hf.mul hg), coordD_fderiv μ hf, coordD_fderiv μ hg,
    ((hf z).hasFDerivAt.mul (hg z).hasFDerivAt).fderiv]
  simp [mul_comm,add_comm]

theorem coordD_sum {ι : Type*} [Fintype ι] {f : ι → Field}
    (hf : ∀ i, Differentiable ℝ (f i)) (μ : Index) (z : SpaceTime) :
    coordD μ (fun y => ∑ i, f i y) z = ∑ i, coordD μ (f i) z := by
  rw [coordD_fderiv μ (Differentiable.fun_sum fun i _ => hf i)]
  simp_rw [coordD_fderiv μ (hf _)]
  rw [(HasFDerivAt.fun_sum (fun i _ => (hf i z).hasFDerivAt)).fderiv]
  simp

/-- Twice the first-kind Christoffel relation. -/
def FirstKindAt (g : Tensor) (Γ : Connection) (z : SpaceTime) : Prop :=
  ∀ c a b, 2 * (∑ k, g k c z * Γ k a b z) =
    coordD a (g b c) z + coordD b (g a c) z - coordD c (g a b) z

def densityCovDiv (Γ : Connection) (D : Tensor) (ν : Index) (z : SpaceTime) : ℝ :=
  (∑ μ, coordD μ (D μ ν) z) + ∑ μ, ∑ b, Γ ν μ b z * D μ b z

private theorem metric_terms (g D : Tensor) (Γ : Connection) (ν : Index) (z : SpaceTime)
    (hs : ∀ i j, D i j z = D j i z) (hk : FirstKindAt g Γ z) :
    (∑ μ, ∑ b, D μ b z * coordD μ (g b ν) z) -
      (∑ μ, ∑ b, D μ b z * coordD ν (g μ b) z) / 2 =
      ∑ μ, ∑ b, ∑ k, D μ b z * (g k ν z * Γ k μ b z) := by
  have swap : (∑ μ, ∑ b, D μ b z * coordD b (g μ ν) z) =
      ∑ μ, ∑ b, D μ b z * coordD μ (g b ν) z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hs a b]
  have H (μ b : Index) : 2 * (∑ k, D μ b z * (g k ν z * Γ k μ b z)) =
      D μ b z * coordD μ (g b ν) z + D μ b z * coordD b (g μ ν) z -
        D μ b z * coordD ν (g μ b) z := by
    rw [← Finset.mul_sum,mul_left_comm,hk ν μ b]
    ring
  have H' := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun μ _ => Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ => H μ b))
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,swap] at H'
  simp only [← Finset.mul_sum]
  linarith

theorem lower_density_divergence (g D : Tensor) (Γ : Connection)
    (hg : ∀ a b, Differentiable ℝ (g a b)) (hd : ∀ a b, Differentiable ℝ (D a b))
    (ν : Index) (z : SpaceTime) (hs : ∀ a b, D a b z = D b a z) (hk : FirstKindAt g Γ z) :
    divergence g D ν z = ∑ k, g k ν z * densityCovDiv Γ D k z := by
  have product (μ : Index) : coordD μ (mixed g D μ ν) z =
      (∑ b, coordD μ (D μ b) z * g b ν z) + ∑ b, D μ b z * coordD μ (g b ν) z := by
    unfold mixed
    rw [coordD_sum (f := fun i y => D μ i y * g i ν y) (fun i => (hd μ i).mul (hg i ν))]
    simp_rw [coordD_product (hd _ _) (hg _ _)]
    rw [Finset.sum_add_distrib]
  unfold divergence densityCovDiv
  simp_rw [product, Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  rw [add_sub_assoc, metric_terms g D Γ ν z hs hk]
  rw [Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro μ _
    ring
  · calc
      _ = ∑ μ, ∑ k, ∑ b, D μ b z * (g k ν z * Γ k μ b z) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ μ, ∑ b, D μ b z * (g k ν z * Γ k μ b z) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro b _
        ring

#print axioms lower_density_divergence
end EMKG.Full.Geometry.Subsidiary
