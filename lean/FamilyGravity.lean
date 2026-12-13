import UniformFamily

/-! Spectral size and difference estimates for the four gravitational
terms of the continuum density, uniform in the pair of family indices.
The fields are read in the physical orthonormal component convention. -/
noncomputable section
namespace EMKG.Uniform.Series
open EMKG.Full EMKG.Physical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {X P : ι → Spatial → V}
  {Y : ι → Spatial → I → V}

theorem q_control (hx : ∀ a, Controlled s δ (fun t x => X t x a)) (hs : 4 ≤ s) (i j : I) :
    Controlled s δ (fun t x => q (X t x) i j) :=
  (hx (index i j)).div_const (if i = j then 1 else Real.sqrt 2) hs

theorem N_control (hx : ∀ a, Controlled s δ (fun t x => X t x a)) :
    Controlled s δ (fun t x => N (X t x)) := hx 6

theorem shift_control (hx : ∀ a, Controlled s δ (fun t x => X t x a)) (i : I) :
    Controlled s δ (fun t x => shift (X t x) i) := hx ⟨i.val + 7, by omega⟩

theorem Controlled.div_recip {f g : ι → Spatial → ℝ}
    (hf : Controlled s δ f) (hr : Controlled s δ (fun t x => (g t x)⁻¹)) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => f t x / g t x) := by
  simpa only [div_eq_mul_inv] using hf.mul hr hs

theorem Controlled.div_scaled {f g : ι → Spatial → ℝ}
    (hf : Controlled s δ f) (hr : Controlled s δ (fun t x => (g t x)⁻¹)) (c : ℝ) (hs : 4 ≤ s) :
    Controlled s δ (fun t x => f t x / (c * g t x)) := by
  simpa only [div_eq_mul_inv,mul_inv_rev] using hf.mul (hr.mul (.const c⁻¹) hs) hs

theorem mix_control (hs : 4 ≤ s) (hx : ∀ a, Controlled s δ (fun t x => X t x a))
    (hp : ∀ a, Controlled s δ (fun t x => P t x a)) (i j : I) :
    Controlled s δ (fun t x => mix (X t x) (P t x) i j) :=
  .sum (fun k => (q_control hx hs i k).mul (q_control hp hs k j) hs) hs

theorem tr_control (hs : 4 ≤ s) (hx : ∀ a, Controlled s δ (fun t x => X t x a))
    (hp : ∀ a, Controlled s δ (fun t x => P t x a)) :
    Controlled s δ (fun t x => tr (X t x) (P t x)) :=
  .sum (fun i => mix_control hs hx hp i i) hs

theorem kinetic_control (κ : ℝ) (hs : 4 ≤ s) (hx : ∀ a, Controlled s δ (fun t x => X t x a))
    (hp : ∀ a, Controlled s δ (fun t x => P t x a))
    (hr : Controlled s δ (fun t x => (vol (X t x))⁻¹)) :
    Controlled s δ (fun t x => kinetic κ (X t x) (P t x)) := by
  have hm := mix_control hs hx hp
  have h1 := Controlled.sum (fun i => Controlled.sum
    (fun j => (hm i j).mul (hm j i) hs) hs) hs
  have h2 := ((tr_control hs hx hp).pow 2 hs).div_const 2 hs
  exact (((N_control hx).mul (.const κ) hs).div_recip hr hs).mul (h1.sub h2 hs) hs

theorem gamma_control (hs : 4 ≤ s) (hy : ∀ i a, Controlled s δ (fun t x => Y t x i a))
    (hi : ∀ i j, Controlled s δ (fun t x => Physical.inv (X t x) i j)) (k i j : I) :
    Controlled s δ (fun t x => gamma (X t x) (Y t x) k i j) := by
  have hq (a : I) := q_control (X := fun t x => Y t x a) (hy a) hs
  exact (Controlled.sum (fun a =>
    (hi k a).mul (((hq i j a).add (hq j i a) hs).sub (hq a i j) hs) hs) hs).div_const 2 hs

theorem K_control (hs : 4 ≤ s) (hx : ∀ a, Controlled s δ (fun t x => X t x a))
    (hy : ∀ i a, Controlled s δ (fun t x => Y t x i a))
    (hi : ∀ i j, Controlled s δ (fun t x => Physical.inv (X t x) i j))
    (hv : Controlled s δ (fun t x => vol (X t x))) (k i j : I) :
    Controlled s δ (fun t x => K (X t x) (Y t x) k i j) := by
  have hq := q_control (X := fun t x => Y t x k) (hy k) hs
  have hN := N_control (X := fun t x => Y t x k) (hy k)
  have h1 := Controlled.sum (fun a => Controlled.sum
    (fun b => (hi a b).mul (hq a b) hs) hs) hs
  have h2 := Controlled.sum (fun a => Controlled.sum
    (fun b => ((hi i a).mul (hq a b) hs).mul (hi b j) hs) hs) hs
  have h3 := (((h1.div_const 2 hs).mul (hi i j) hs).sub h2 hs)
  exact ((hN.mul hv hs).mul (hi i j) hs).add (((N_control hx).mul hv hs).mul h3 hs) hs

theorem curvature_control (κ : ℝ) (hs : 4 ≤ s) (hx : ∀ a, Controlled s δ (fun t x => X t x a))
    (hy : ∀ i a, Controlled s δ (fun t x => Y t x i a))
    (hi : ∀ i j, Controlled s δ (fun t x => Physical.inv (X t x) i j))
    (hv : Controlled s δ (fun t x => vol (X t x))) :
    Controlled s δ (fun t x => curvature κ (X t x) (Y t x)) := by
  have hg := gamma_control hs hy hi
  have hk := K_control hs hx hy hi hv
  have h1 (i j : I) := Controlled.sum (fun k =>
    ((hg k i j).mul (hk k i j) hs).sub ((hg k i k).mul (hk j i j) hs) hs) hs
  have h2 (i j : I) := Controlled.sum (fun k => Controlled.sum (fun l =>
    ((hg k k l).mul (hg l i j) hs).sub ((hg k j l).mul (hg l i k) hs) hs) hs) hs
  have h3 (i j : I) := (((N_control hx).mul hv hs).mul (hi i j) hs).mul (h2 i j) hs
  exact (Controlled.sum (fun i => Controlled.sum
    (fun j => (h1 i j).sub (h3 i j) hs) hs) hs).div_const κ hs

theorem transport_control (hs : 4 ≤ s) (hx : ∀ a, Controlled s δ (fun t x => X t x a))
    (hp : ∀ a, Controlled s δ (fun t x => P t x a))
    (hy : ∀ i a, Controlled s δ (fun t x => Y t x i a)) :
    Controlled s δ (fun t x => transport (X t x) (P t x) (Y t x)) := by
  have hq := q_control hx hs
  have hβ (i : I) := shift_control (X := fun t x => Y t x i) (hy i)
  have hyq (i : I) := q_control (X := fun t x => Y t x i) (hy i) hs
  have h1 (i j k : I) := (shift_control hx k).mul (hyq k i j) hs
  have h2 (i j k : I) := (hq k j).mul (hβ i k) hs
  have h3 (i j k : I) := (hq i k).mul (hβ j k) hs
  exact .sum (fun i => Controlled.sum (fun j => Controlled.sum (fun k =>
    (q_control hp hs i j).mul (((h1 i j k).add (h2 i j k) hs).add (h3 i j k) hs) hs) hs) hs) hs

theorem driver_control (κ : ℝ) (hs : 4 ≤ s) (hx : ∀ a, Controlled s δ (fun t x => X t x a))
    (hp : ∀ a, Controlled s δ (fun t x => P t x a))
    (hy : ∀ i a, Controlled s δ (fun t x => Y t x i a))
    (hi : ∀ i j, Controlled s δ (fun t x => Physical.inv (X t x) i j))
    (hr : Controlled s δ (fun t x => (vol (X t x))⁻¹)) :
    Controlled s δ (fun t x => driver κ (X t x) (P t x) (Y t x)) := by
  have hN := N_control hx
  have hP := N_control hp
  have hβ (i : I) := shift_control (X := fun t x => Y t x i) (hy i)
  have hdN (i : I) := N_control (X := fun t x => Y t x i) (hy i)
  have hg := gamma_control hs hy hi
  have hk (n : ℕ) (c : ℝ) :=
    ((Controlled.const κ).mul (hN.pow n hs) hs).div_scaled hr c hs
  have h1 := Controlled.sum (fun i => (shift_control hx i).mul (hdN i) hs) hs
  have h2 := (hk 2 2).mul (tr_control hs hx hp) hs
  have h3 := (hk 3 8).mul hP hs
  have h4 (i : I) := Controlled.sum (fun j => (shift_control hx j).mul (hβ j i) hs) hs
  have h5 (i : I) := (hN.pow 2 hs).mul (Controlled.sum (fun j => Controlled.sum
    (fun k => (hi j k).mul (hg i j k) hs) hs) hs) hs
  have h6 (i : I) := hN.mul (Controlled.sum (fun j => (hi i j).mul (hdN j) hs) hs) hs
  have h7 (i : I) := (hk 3 2).mul (Controlled.sum
    (fun j => (hi i j).mul (shift_control hp j) hs) hs) hs
  exact (hP.mul ((h1.sub h2 hs).add h3 hs) hs).add (Controlled.sum (fun i =>
    (shift_control hp i).mul ((((h4 i).add (h5 i) hs).sub (h6 i) hs).sub (h7 i) hs) hs) hs) hs

/-- All four continuum gravity terms have common size and difference
constants over the whole family, provided the metric factors do. -/
theorem gravity_control (κ : ℝ) (hs : 4 ≤ s) (hx : ∀ a, Controlled s δ (fun t x => X t x a))
    (hp : ∀ a, Controlled s δ (fun t x => P t x a))
    (hy : ∀ i a, Controlled s δ (fun t x => Y t x i a))
    (hi : ∀ i j, Controlled s δ (fun t x => Physical.inv (X t x) i j))
    (hv : Controlled s δ (fun t x => vol (X t x)))
    (hr : Controlled s δ (fun t x => (vol (X t x))⁻¹)) :
    Controlled s δ (fun t x => kinetic κ (X t x) (P t x) + curvature κ (X t x) (Y t x) +
      transport (X t x) (P t x) (Y t x) + driver κ (X t x) (P t x) (Y t x)) :=
  (((kinetic_control κ hs hx hp hr).add (curvature_control κ hs hx hy hi hv) hs).add
    (transport_control hs hx hp hy) hs).add (driver_control κ hs hx hp hy hi hr) hs

#print axioms q_control
#print axioms N_control
#print axioms shift_control
#print axioms Controlled.div_recip
#print axioms Controlled.div_scaled
#print axioms mix_control
#print axioms tr_control
#print axioms kinetic_control
#print axioms gamma_control
#print axioms K_control
#print axioms curvature_control
#print axioms transport_control
#print axioms driver_control
#print axioms gravity_control

end EMKG.Uniform.Series
