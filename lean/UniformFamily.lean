import VolumeRoot

/-! Uniform spectral size and difference bounds for a family of real
fields with arbitrary index set. The constants precede both indices. -/
noncomputable section
namespace EMKG.Uniform.Series
open Full
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Controlled (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (f : ι → Spatial → ℝ) : Prop :=
  ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧ ∀ t u,
    Twin s (fun x => (f t x:ℂ)) (fun x => (f u x:ℂ)) A (D*δ t u)

variable {s : ℕ} {ι : Type} {δ : ι → ι → ℝ} {f g : ι → Spatial → ℝ} {A D : ℝ}

theorem Controlled.of_twin (ha : 0 ≤ A) (hd : 0 ≤ D)
    (h : ∀ t u, Twin s (fun x => (f t x:ℂ)) (fun x => (f u x:ℂ)) A (D*δ t u)) :
    Controlled s δ f := ⟨A,D,ha,hd,h⟩

theorem Controlled.const (c : ℝ) : Controlled s δ (fun _ _ => c) := by
  let a := fun n : Freq => if n = 0 then (c:ℂ) else 0
  have cap : Cap s a ‖(c:ℂ)‖ := by
    refine ⟨norm_nonneg _,fun Ω => ?_⟩
    unfold Budget
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert (0:Freq) Ω)
      (fun _ _ _ => sq_nonneg _)) ?_
    rw [Finset.sum_eq_single_of_mem (0 : Freq) (Finset.mem_insert_self _ _)]
    · simp [a,wt]
    · intro j _ hj
      simp [a,hj]
  have eq (x : Spatial) : synth a x = c := by
    rw [synth,tsum_eq_single 0]
    · simp [a,phase,PositiveStep.argument]
    · intro n hn
      simp [a,hn]
  refine ⟨_,0, norm_nonneg (c:ℂ), le_rfl,fun _ _ => ⟨a,a,eq,eq,cap,cap,?_⟩⟩
  rw [sub_self,zero_mul]
  exact cap_zero s

theorem Controlled.add (hf : Controlled s δ f) (hg : Controlled s δ g) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => f t x+g t x) := by
  obtain ⟨A,D,ha,hd,h⟩ := hf
  obtain ⟨B,E,hb,he,k⟩ := hg
  obtain ⟨C,_,m⟩ := moment_exists
  refine ⟨A+B,D+E,by positivity,by positivity,fun t u => ?_⟩
  simpa only [Complex.ofReal_add,add_mul] using (h t u).add (k t u) m hs

theorem Controlled.sub (hf : Controlled s δ f) (hg : Controlled s δ g) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => f t x-g t x) := by
  obtain ⟨A,D,ha,hd,h⟩ := hf
  obtain ⟨B,E,hb,he,k⟩ := hg
  obtain ⟨C,_,m⟩ := moment_exists
  refine ⟨A+B,D+E,by positivity,by positivity,fun t u => ?_⟩
  simpa only [Complex.ofReal_sub,add_mul] using (h t u).sub (k t u) m hs

theorem Controlled.mul (hf : Controlled s δ f) (hg : Controlled s δ g) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => f t x*g t x) := by
  obtain ⟨A,D,ha,hd,h⟩ := hf
  obtain ⟨B,E,hb,he,k⟩ := hg
  obtain ⟨C,hc,m⟩ := moment_exists
  have c := zero_le_one.trans hc
  have p := gain_nonneg c s
  refine ⟨gain C s*A*B,gain C s*D*B + gain C s*A*E,by positivity,by positivity,fun t u => ?_⟩
  simp only [Complex.ofReal_mul]
  rw [show (gain C s*D*B + gain C s*A*E)*δ t u =
    gain C s*(D*δ t u)*B + gain C s*A*(E*δ t u) by ring]
  exact (h t u).mul (k t u) m c hs

theorem Controlled.div_const (hf : Controlled s δ f) (c : ℝ) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => f t x/c) := by
  simpa only [div_eq_mul_inv] using hf.mul (.const c⁻¹) hs

theorem Controlled.pow (hf : Controlled s δ f) (n : ℕ) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => f t x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf hs

theorem Controlled.sum {α : Type} [Fintype α] {f : α → ι → Spatial → ℝ}
    (h : ∀ i, Controlled s δ (f i)) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => ∑ i, f i t x) := by
  classical
  have aux (Ω : Finset α) : Controlled s δ (fun t x => ∑ i ∈ Ω, f i t x) := by
    induction Ω using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const 0
    | @insert i Ω hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih hs
  exact aux Finset.univ

theorem Controlled.centered (ha : 0 ≤ A) (hd : 0 ≤ D)
    (h : ∀ t u, Twin s (fun x => (f t x:ℂ)-1) (fun x => (f u x:ℂ)-1) A (D*δ t u))
    (hs : 4 ≤ s) : Controlled s δ f := by
  have a : Controlled s δ (fun t x => f t x - 1) :=
    .of_twin ha hd (fun t u => by simpa only [Complex.ofReal_sub,Complex.ofReal_one] using h t u)
  simpa only [sub_add_cancel] using a.add (.const 1) hs

#print axioms Controlled.of_twin
#print axioms Controlled.const
#print axioms Controlled.add
#print axioms Controlled.sub
#print axioms Controlled.mul
#print axioms Controlled.div_const
#print axioms Controlled.pow
#print axioms Controlled.sum
#print axioms Controlled.centered
end EMKG.Uniform.Series
