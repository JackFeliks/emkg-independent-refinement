import VariationAlgebra
/-! Lift the decompositions in FamilyGravity from controlled values to
expressions closed under variation on the open chart. -/
noncomputable section
namespace EMKG.Uniform.Variation
open Full Physical Relative Full.MatterSymbol Series Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {j : ι → Spatial → OJet}

variable {J : ι → Spatial → OJet} {X P : OJet → V} {Y : OJet → I → V}
variable {f g : OJet → ℝ}

theorem Gen.add (hf : Gen s δ J f) (hg : Gen s δ J g) (_hs : 4 ≤ s) :
    Gen s δ J (fun x => f x + g x) := hf.plus hg

theorem Gen.mul (hf : Gen s δ J f) (hg : Gen s δ J g) (_hs : 4 ≤ s) :
    Gen s δ J (fun x => f x * g x) := hf.prod hg

theorem Gen.sub (hf : Gen s δ J f) (hg : Gen s δ J g) (_hs : 4 ≤ s) :
    Gen s δ J (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.plus ((Gen.const (-1)).prod hg)

theorem Gen.div_const (hf : Gen s δ J f) (c : ℝ) (_hs : 4 ≤ s) :
    Gen s δ J (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.prod (.const c⁻¹)

theorem Gen.pow (hf : Gen s δ J f) (n : ℕ) (_hs : 4 ≤ s) :
    Gen s δ J (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const 1
  | succ n ih => simp only [pow_succ]; exact ih.prod hf

theorem Gen.sum {α : Type} [Fintype α] {f : α → OJet → ℝ}
    (h : ∀ i, Gen s δ J (f i)) (hs : 4 ≤ s) :
    Gen s δ J (fun x => ∑ i, f i x) := by
  classical
  have aux (Ω : Finset α) : Gen s δ J (fun x => ∑ i ∈ Ω, f i x) := by
    induction Ω using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const 0
    | @insert i Ω hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih hs
  exact aux Finset.univ


theorem q_control (hx : ∀ a, Gen s δ J (fun x => X x a)) (hs : 4 ≤ s) (i j : I) :
    Gen s δ J (fun x => q (X x) i j) :=
  (hx (index i j)).div_const (if i = j then 1 else Real.sqrt 2) hs

theorem N_control (hx : ∀ a, Gen s δ J (fun x => X x a)) :
    Gen s δ J (fun x => N (X x)) := hx 6

theorem shift_control (hx : ∀ a, Gen s δ J (fun x => X x a)) (i : I) :
    Gen s δ J (fun x => shift (X x) i) := hx ⟨i.val + 7, by omega⟩

theorem Gen.div_recip 
    (hf : Gen s δ J f) (hr : Gen s δ J (fun x => (g x)⁻¹)) (hs : 4 ≤ s) :
    Gen s δ J (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hr hs

theorem Gen.div_scaled 
    (hf : Gen s δ J f) (hr : Gen s δ J (fun x => (g x)⁻¹)) (c : ℝ) (hs : 4 ≤ s) :
    Gen s δ J (fun x => f x / (c * g x)) := by
  simpa only [div_eq_mul_inv,mul_inv_rev] using hf.mul (hr.mul (.const c⁻¹) hs) hs

theorem mix_control (hs : 4 ≤ s) (hx : ∀ a, Gen s δ J (fun x => X x a))
    (hp : ∀ a, Gen s δ J (fun x => P x a)) (i j : I) :
    Gen s δ J (fun x => mix (X x) (P x) i j) :=
  .sum (fun k => (q_control hx hs i k).mul (q_control hp hs k j) hs) hs

theorem tr_control (hs : 4 ≤ s) (hx : ∀ a, Gen s δ J (fun x => X x a))
    (hp : ∀ a, Gen s δ J (fun x => P x a)) :
    Gen s δ J (fun x => tr (X x) (P x)) :=
  .sum (fun i => mix_control hs hx hp i i) hs

theorem kinetic_control (κ : ℝ) (hs : 4 ≤ s) (hx : ∀ a, Gen s δ J (fun x => X x a))
    (hp : ∀ a, Gen s δ J (fun x => P x a))
    (hr : Gen s δ J (fun x => (vol (X x))⁻¹)) :
    Gen s δ J (fun x => kinetic κ (X x) (P x)) := by
  have hm := mix_control hs hx hp
  have h1 := Gen.sum (fun i => Gen.sum
    (fun j => (hm i j).mul (hm j i) hs) hs) hs
  have h2 := ((tr_control hs hx hp).pow 2 hs).div_const 2 hs
  exact (((N_control hx).mul (.const κ) hs).div_recip hr hs).mul (h1.sub h2 hs) hs

theorem gamma_control (hs : 4 ≤ s) (hy : ∀ i a, Gen s δ J (fun x => Y x i a))
    (hi : ∀ i j, Gen s δ J (fun x => Physical.inv (X x) i j)) (k i j : I) :
    Gen s δ J (fun x => gamma (X x) (Y x) k i j) := by
  have hq (a : I) := q_control (X := fun x => Y x a) (hy a) hs
  exact (Gen.sum (fun a =>
    (hi k a).mul (((hq i j a).add (hq j i a) hs).sub (hq a i j) hs) hs) hs).div_const 2 hs

theorem K_control (hs : 4 ≤ s) (hx : ∀ a, Gen s δ J (fun x => X x a))
    (hy : ∀ i a, Gen s δ J (fun x => Y x i a))
    (hi : ∀ i j, Gen s δ J (fun x => Physical.inv (X x) i j))
    (hv : Gen s δ J (fun x => vol (X x))) (k i j : I) :
    Gen s δ J (fun x => K (X x) (Y x) k i j) := by
  have hq := q_control (X := fun x => Y x k) (hy k) hs
  have hN := N_control (X := fun x => Y x k) (hy k)
  have h1 := Gen.sum (fun a => Gen.sum
    (fun b => (hi a b).mul (hq a b) hs) hs) hs
  have h2 := Gen.sum (fun a => Gen.sum
    (fun b => ((hi i a).mul (hq a b) hs).mul (hi b j) hs) hs) hs
  have h3 := (((h1.div_const 2 hs).mul (hi i j) hs).sub h2 hs)
  exact ((hN.mul hv hs).mul (hi i j) hs).add (((N_control hx).mul hv hs).mul h3 hs) hs

theorem curvature_control (κ : ℝ) (hs : 4 ≤ s) (hx : ∀ a, Gen s δ J (fun x => X x a))
    (hy : ∀ i a, Gen s δ J (fun x => Y x i a))
    (hi : ∀ i j, Gen s δ J (fun x => Physical.inv (X x) i j))
    (hv : Gen s δ J (fun x => vol (X x))) :
    Gen s δ J (fun x => curvature κ (X x) (Y x)) := by
  have hg := gamma_control hs hy hi
  have hk := K_control hs hx hy hi hv
  have h1 (i j : I) := Gen.sum (fun k =>
    ((hg k i j).mul (hk k i j) hs).sub ((hg k i k).mul (hk j i j) hs) hs) hs
  have h2 (i j : I) := Gen.sum (fun k => Gen.sum (fun l =>
    ((hg k k l).mul (hg l i j) hs).sub ((hg k j l).mul (hg l i k) hs) hs) hs) hs
  have h3 (i j : I) := (((N_control hx).mul hv hs).mul (hi i j) hs).mul (h2 i j) hs
  exact (Gen.sum (fun i => Gen.sum
    (fun j => (h1 i j).sub (h3 i j) hs) hs) hs).div_const κ hs

theorem transport_control (hs : 4 ≤ s) (hx : ∀ a, Gen s δ J (fun x => X x a))
    (hp : ∀ a, Gen s δ J (fun x => P x a))
    (hy : ∀ i a, Gen s δ J (fun x => Y x i a)) :
    Gen s δ J (fun x => transport (X x) (P x) (Y x)) := by
  have hq := q_control hx hs
  have hβ (i : I) := shift_control (X := fun x => Y x i) (hy i)
  have hyq (i : I) := q_control (X := fun x => Y x i) (hy i) hs
  have h1 (i j k : I) := (shift_control hx k).mul (hyq k i j) hs
  have h2 (i j k : I) := (hq k j).mul (hβ i k) hs
  have h3 (i j k : I) := (hq i k).mul (hβ j k) hs
  exact .sum (fun i => Gen.sum (fun j => Gen.sum (fun k =>
    (q_control hp hs i j).mul (((h1 i j k).add (h2 i j k) hs).add (h3 i j k) hs) hs) hs) hs) hs

theorem driver_control (κ : ℝ) (hs : 4 ≤ s) (hx : ∀ a, Gen s δ J (fun x => X x a))
    (hp : ∀ a, Gen s δ J (fun x => P x a))
    (hy : ∀ i a, Gen s δ J (fun x => Y x i a))
    (hi : ∀ i j, Gen s δ J (fun x => Physical.inv (X x) i j))
    (hr : Gen s δ J (fun x => (vol (X x))⁻¹)) :
    Gen s δ J (fun x => driver κ (X x) (P x) (Y x)) := by
  have hN := N_control hx
  have hP := N_control hp
  have hβ (i : I) := shift_control (X := fun x => Y x i) (hy i)
  have hdN (i : I) := N_control (X := fun x => Y x i) (hy i)
  have hg := gamma_control hs hy hi
  have hk (n : ℕ) (c : ℝ) :=
    ((Gen.const κ).mul (hN.pow n hs) hs).div_scaled hr c hs
  have h1 := Gen.sum (fun i => (shift_control hx i).mul (hdN i) hs) hs
  have h2 := (hk 2 2).mul (tr_control hs hx hp) hs
  have h3 := (hk 3 8).mul hP hs
  have h4 (i : I) := Gen.sum (fun j => (shift_control hx j).mul (hβ j i) hs) hs
  have h5 (i : I) := (hN.pow 2 hs).mul (Gen.sum (fun j => Gen.sum
    (fun k => (hi j k).mul (hg i j k) hs) hs) hs) hs
  have h6 (i : I) := hN.mul (Gen.sum (fun j => (hi i j).mul (hdN j) hs) hs) hs
  have h7 (i : I) := (hk 3 2).mul (Gen.sum
    (fun j => (hi i j).mul (shift_control hp j) hs) hs) hs
  exact (hP.mul ((h1.sub h2 hs).add h3 hs) hs).add (Gen.sum (fun i =>
    (shift_control hp i).mul ((((h4 i).add (h5 i) hs).sub (h6 i) hs).sub (h7 i) hs) hs) hs) hs


theorem gravity_control (κ : ℝ) (hs : 4 ≤ s) (hx : ∀ a, Gen s δ J (fun x => X x a))
    (hp : ∀ a, Gen s δ J (fun x => P x a))
    (hy : ∀ i a, Gen s δ J (fun x => Y x i a))
    (hi : ∀ i j, Gen s δ J (fun x => Physical.inv (X x) i j))
    (hv : Gen s δ J (fun x => vol (X x)))
    (hr : Gen s δ J (fun x => (vol (X x))⁻¹)) :
    Gen s δ J (fun x => kinetic κ (X x) (P x) + curvature κ (X x) (Y x) +
      transport (X x) (P x) (Y x) + driver κ (X x) (P x) (Y x)) :=
  (((kinetic_control κ hs hx hp hr).add (curvature_control κ hs hx hy hi hv) hs).add
    (transport_control hs hx hp hy) hs).add (driver_control κ hs hx hp hy hi hr) hs


#print axioms gravity_control
end EMKG.Uniform.Variation
