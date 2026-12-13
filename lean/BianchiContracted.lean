import BianchiMetric

/-! Twice contracting the differential Bianchi identity in coordinates.
Parallel transport accounts for each tensor slot before contraction. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1800000

def TorsionFree (Γ : Index → EndField) : Prop :=
  ∀ i j z a, Γ i z a j = Γ j z a i

abbrev TwoForm := Index → Index → EndField

def tensorD (Γ : Index → EndField) (U : TwoForm) (i j k a b : Index) (z : SpaceTime) :=
  upperD Γ i (U j k) z a b -
    ∑ l, (Γ i z l j * U l k z a b + Γ i z l k * U j l z a b)

theorem tensorD_cyclic {Γ : Index → EndField} (ht : TorsionFree Γ)
    {U : TwoForm} (hl : ∀ i j, U i j = -U j i)
    (hc : ∀ i j k, upperD Γ i (U j k) + upperD Γ j (U k i) + upperD Γ k (U i j) = 0)
    (i j k a b : Index) (z : SpaceTime) :
    tensorD Γ U i j k a b z + tensorD Γ U j k i a b z + tensorD Γ U k i j a b z = 0 := by
  have C := congrArg (fun F : EndField => F z a b) (hc i j k)
  change upperD Γ i (U j k) z a b + upperD Γ j (U k i) z a b + upperD Γ k (U i j) z a b = 0 at C
  have L (p q : Index) : U p q z a b = -U q p z a b :=
    congrArg (fun F : EndField => F z a b) (hl p q)
  have canc : ∀ l, (Γ i z l j * U l k z a b + Γ i z l k * U j l z a b) +
      (Γ j z l k * U l i z a b + Γ j z l i * U k l z a b) +
      (Γ k z l i * U l j z a b + Γ k z l j * U i l z a b) = 0 := by
    intro l
    rw [ht j i z l,ht k i z l,ht k j z l,L k l,L j l,L i l]
    ring
  unfold tensorD
  have E := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => canc l)
  simp only [Finset.sum_add_distrib,Finset.sum_const_zero] at E ⊢
  linarith

theorem upperD_neg {Γ : Index → EndField} {F : EndField} (hf : smoothEnd F) (i : Index) :
    upperD Γ i (-F) = -upperD Γ i F := by
  simp only [upperD,md_neg hf,mul_neg,neg_mul,← neg_add]

theorem upperD_trans (Γ : Index → EndField) (F : EndField) (i : Index) :
    trans (upperD Γ i F) = upperD Γ i (trans F) := by
  simp only [upperD,trans_add,trans_mul,trans_md,trans_trans]
  abel

theorem tensorD_skew_lower {Γ : Index → EndField} {U : TwoForm} (hu : ∀ i j, smoothEnd (U i j))
    (hl : ∀ i j, U i j = -U j i) (i j k a b : Index) (z : SpaceTime) :
    tensorD Γ U i j k a b z = -tensorD Γ U i k j a b z := by
  unfold tensorD
  have L (p q : Index) : U p q z a b = -U q p z a b :=
    congrArg (fun F : EndField => F z a b) (hl p q)
  rw [hl j k,upperD_neg (hu k j)]
  simp only [Pi.neg_apply,Matrix.neg_apply,neg_sub]
  have E : (∑ l, (Γ i z l j * U l k z a b + Γ i z l k * U j l z a b)) =
      -(∑ l, (Γ i z l k * U l j z a b + Γ i z l j * U k l z a b)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [L k l,L l j]
    ring
  linarith

theorem tensorD_skew_upper {Γ : Index → EndField} {U : TwoForm} (hu : ∀ i j, smoothEnd (U i j))
    (hs : ∀ i j, trans (U i j) = -U i j) (i j k a b : Index) (z : SpaceTime) :
    tensorD Γ U i j k a b z = -tensorD Γ U i j k b a z := by
  have S (p q : Index) : U p q z a b = -U p q z b a :=
    congrArg (fun F : EndField => F z b a) (hs p q)
  have d := calc
    trans (upperD Γ i (U j k)) = upperD Γ i (trans (U j k)) := upperD_trans _ _ _
    _ = -upperD Γ i (U j k) := by rw [hs,upperD_neg (hu j k)]
  have ds : upperD Γ i (U j k) z a b = -upperD Γ i (U j k) z b a :=
    congrArg (fun F : EndField => F z b a) d
  unfold tensorD
  simp_rw [ds,S _ _,mul_neg,← neg_add,Finset.sum_neg_distrib]
  ring

def mixedRicci (U : TwoForm) (a j : Index) : Field := fun z => ∑ s, U s j z s a
def scalarRicci (U : TwoForm) : Field := fun z => ∑ a, mixedRicci U a a z

def mixedD (Γ : Index → EndField) (P : Tensor) (i a j : Index) (z : SpaceTime) : ℝ :=
  coordD i (P a j) z + ∑ l, (Γ i z a l * P l j z - Γ i z l j * P a l z)

theorem contracted_derivative (Γ : Index → EndField) (U : TwoForm) (hu : ∀ i j, smoothEnd (U i j))
    (i a j : Index) (z : SpaceTime) :
    (∑ s, tensorD Γ U i s j s a z) = mixedD Γ (mixedRicci U) i a j z := by
  have cancel : (∑ s, ∑ l, Γ i z s l * U s j z l a) =
      ∑ s, ∑ l, Γ i z l s * U l j z s a := Finset.sum_comm
  unfold tensorD upperD mixedD mixedRicci
  change (∑ s, (((coordD i (fun w => U s j w s a) z + ∑ l, Γ i z s l * U s j z l a) +
    ∑ l, U s j z s l * Γ i z a l) -
    ∑ l, (Γ i z l s * U l j z s a + Γ i z l j * U s l z s a))) = _
  rw [coordD_sum (f := fun s w => U s j w s a) (fun s => (hu s j s a).differentiable (by simp))]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,cancel]
  have A : (∑ s, ∑ l, U s j z s l * Γ i z a l) = ∑ l, ∑ s, Γ i z a l * U s j z s l := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [mul_comm]
  have B : (∑ s, ∑ l, Γ i z l j * U s l z s a) =
      ∑ l, ∑ s, Γ i z l j * U s l z s a := Finset.sum_comm
  rw [A,B]
  ring

theorem trace_mixedD (Γ : Index → EndField) (P : Tensor) (hp : ∀ i j, Differentiable ℝ (P i j))
    (i : Index) (z : SpaceTime) :
    (∑ a, mixedD Γ P i a a z) = coordD i (fun w => ∑ a, P a a w) z := by
  unfold mixedD
  rw [coordD_sum (f := fun a => P a a) (fun a => hp a a)]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have eq : (∑ a, ∑ l, Γ i z a l * P l a z) =
      ∑ a, ∑ l, Γ i z l a * P a l z := Finset.sum_comm
  rw [eq]
  ring

/-- The factor 2 comes from the two antisymmetric index pairs of curvature. -/
theorem twice_contracted {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i))
    {Q : EndField} (hQ : smoothEnd Q) (hc : ParallelInverse Γ Q) (hs : trans Q = Q)
    (ht : TorsionFree Γ) (j : Index) (z : SpaceTime) :
    2 * (∑ a, mixedD Γ (mixedRicci (raisedCurvature Γ Q)) a a j z) =
      coordD j (scalarRicci (raisedCurvature Γ Q)) z := by
  let U := raisedCurvature Γ Q
  have hu (i k) : smoothEnd (U i k) := (smoothCurvature hΓ i k).mul hQ
  have hp (i k) : Differentiable ℝ (mixedRicci U i k) :=
    (ContDiff.sum (n := ∞) (fun s _ => hu s k s i)).differentiable (by simp)
  have l := tensorD_skew_lower (Γ := Γ) hu (raised_skew_lower Γ Q)
  have s := tensorD_skew_upper (Γ := Γ) hu (raised_skew_upper hΓ hQ hc hs)
  have cyc := tensorD_cyclic ht (raised_skew_lower Γ Q) (raised_bianchi hΓ hQ hc)
  have elem (a b : Index) :
      tensorD Γ U a b j b a z + tensorD Γ U b a j a b z = tensorD Γ U j a b a b z := by
    have H := cyc a b j b a z
    change tensorD Γ U a b j b a z + tensorD Γ U b j a b a z + tensorD Γ U j a b b a z = 0 at H
    rw [l b j a b a z,s b a j b a z,s j a b b a z] at H
    linarith
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun a _ => Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ => elem a b))
  simp only [Finset.sum_add_distrib] at h
  have e : (∑ a, ∑ b, tensorD Γ U b a j a b z) = ∑ a, ∑ b, tensorD Γ U a b j b a z :=
    Finset.sum_comm
  rw [e] at h
  rw [Finset.sum_comm (f := fun a b => tensorD Γ U j a b a b z)] at h
  simp only [contracted_derivative Γ U hu] at h
  rw [trace_mixedD Γ (mixedRicci U) hp] at h
  change 2 * (∑ a, mixedD Γ (mixedRicci U) a a j z) = coordD j (fun w => ∑ a, mixedRicci U a a w) z
  linarith

#print axioms twice_contracted
end EMKG.Full.Geometry.Subsidiary
