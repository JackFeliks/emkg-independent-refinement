import MatterCore
import GravityDrive

/-!
# Relative energy of the matter summand at a moving configuration

The matter directions of the full canonical variation cancel exactly.
The ten configuration directions remain and contribute the difference
of the algebraic stresses paired with the difference of the Hamiltonian
configuration velocities. The reference tangent d can differ from its
Hamiltonian vector b. The cost of this difference is measured after the
same observations as the state error.
-/

noncomputable section
namespace EMKG.Full
open Relative Finset Repair.JetVariation
open scoped RealInnerProductSpace
open Repair.Midpoint.Gauge (Shifts State pairing dot)
open Physical (coeff wave)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

/-- Differentiate a relative local sum before using the equations.
The first term includes the reference residual. -/
private theorem derivative_with_work {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype G]
    (f : E → ℝ) (o : E) (D : G → P →L[ℝ] E)
    {u v : ℝ → P} {t : ℝ} {a d : P} (b : P) {S : Set E} {C : ℝ}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v d t)
    (ctrl : Control f S C) (hx : ∀ i, slots o D (u t) i ∈ S)
    (hy : ∀ i, slots o D (v t) i ∈ S) :
    HasDerivAt (fun s => relative f o D (u s) (v s))
      (power f o D (u t) (v t) d b +
        (work f o D (u t) (a-b) - work f o D (v t) (a-b))) t := by
  have H (i : G) (_ : i ∈ (univ : Finset G)) :=
    rel_deriv f (((D i).hasFDerivAt.comp_hasDerivAt t hu).const_add o)
      (((D i).hasFDerivAt.comp_hasDerivAt t hv).const_add o)
      (ctrl.smooth _ (hx i)) (ctrl.smooth _ (hy i))
  have hz := HasDerivAt.fun_sum H
  convert hz using 1 <;> try rfl
  simp only [power, work, rem, slots, Function.comp_apply, sub_apply, map_sub,
    sum_sub_distrib]
  ring

private theorem gradient_along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (j w : E) (hf : ContDiffAt ℝ 3 f j) :
    HasDerivAt (fun s : ℝ => f (j + s • w)) (grad f j w) 0 := by
  have hu : HasDerivAt (fun s : ℝ => j + s • w) w 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add j)
  exact (hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)

private theorem add_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →L[ℝ] ℝ) (u v : E) : f (u+v) = f u + f v := map_add f u v

private theorem mat_dep (e μ : ℝ) (j k : Jet) (hh : j.1 = k.1)
    (hx : j.2.1.1 = k.2.1.1) (hm : j.2.2 = k.2.2) :
    mat e μ j = mat e μ k := by
  unfold mat
  rw [hh, hx, hm]

variable {G : Type} [Fintype G] (T : Shifts G) (h κ e μ : ℝ)

private theorem matter_variation (x : G) (j : Jet) (hj : Domain j) (w : Phase G) :
    grad (mat e μ) j (J T h x w) =
      grad (density κ e μ) j (J T h x (0,w.2)) +
      grad (mat e μ) j (testX (w.1.1 x)) := by
  let m := J T h x (0,w.2)
  let c := testX (w.1.1 x)
  have hz : m.2.1 = 0 := by
    change observeG T h x 0 = 0
    exact map_zero _
  have hs := mat_smooth e μ j hj
  have hm : grad (mat e μ) j m = grad (density κ e μ) j m := by
    have hu := (gradient_along _ j m hs).const_add (vac κ j)
    apply hu.unique
    apply (gradient_along _ j m (smooth κ e μ j hj)).congr_of_eventuallyEq
    filter_upwards with s
    rw [density_split]
    have he : (j + s • m).2.1 = j.2.1 := by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, hz, smul_zero, add_zero]
    unfold vac
    rw [he]
  have hw : grad (mat e μ) j (J T h x w) = grad (mat e μ) j (m+c) := by
    apply (gradient_along _ j _ hs).unique
    apply (gradient_along _ j (m+c) hs).congr_of_eventuallyEq
    filter_upwards with s
    apply mat_dep
    · change j.1 + s • (0 : ℝ) = j.1 + s • ((0 : ℝ) + 0)
      rw [add_zero]
    · change j.2.1.1 + s • (w.1.1 x) = j.2.1.1 + s • (m.2.1.1 + w.1.1 x)
      rw [hz, Prod.fst_zero, zero_add]
    · change j.2.2 + s • (MatterLift.extract T h x w.2) =
        j.2.2 + s • (MatterLift.extract T h x w.2 + 0)
      rw [add_zero]
  rw [hw, add_eval (E := Jet), hm]


private def configWork (y w : Phase G) : ℝ :=
  ∑ x, grad (mat e μ) (slots (base h) (J T h) y x) (testX (w.1.1 x))

private theorem split_work (U : Region) (y a w : Phase G)
    (hh : h ≠ 0) (he : e ≠ 0) (hy : Inside T h U y)
    (ha : Canonical (H T h κ e μ) omega y a) :
    work (mat e μ) (base h) (J T h) y w =
      omega a (0,w.2) + configWork T h e μ y w := by
  obtain ⟨C,ctrl⟩ := uniform_control κ e μ U.S U.hc U.hv U.hs
  rw [H_eq T h κ e μ hh he] at ha
  have hw := canonical_work (density κ e μ) (base h) (J T h) ctrl hy ha (0,w.2)
  rw [← hw]
  unfold work configWork
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => matter_variation T h κ e μ x _ (U.hs _ (hy x)) w

private theorem omega_matter_sub (a b : Phase G) (w : State G) :
    omega a (0,w) - omega b (0,w) = omega (0,(a-b).2) (0,w) := by
  simp only [omega, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, inner_zero_right, sum_const_zero,
    Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, pairing, dot, sub_mul, sum_sub_distrib, sum_add_distrib]
  ring

private theorem cancel_work (U : Region) (y z a b : Phase G)
    (hh : h ≠ 0) (he : e ≠ 0) (hy : Inside T h U y) (hz : Inside T h U z)
    (ha : Canonical (H T h κ e μ) omega y a) (hb : Canonical (H T h κ e μ) omega z b) :
    work (mat e μ) (base h) (J T h) y (a-b) - work (mat e μ) (base h) (J T h) z (a-b) =
      configWork T h e μ y (a-b) - configWork T h e μ z (a-b) := by
  rw [split_work T h κ e μ U y a _ hh he hy ha, split_work T h κ e μ U z b _ hh he hz hb]
  have hw := omega_matter_sub a b (a-b).2
  have hsk := skew (ι := G) (0,(a-b).2) (0,(a-b).2)
  linarith

/-- At a single state its Hamiltonian vector determines the configuration
velocity, even when the path used for comparison has a different tangent. -/
theorem canonical_config (U : Region) (y a : Phase G)
    (hh : h ≠ 0) (he : e ≠ 0) (hy : Inside T h U y)
    (ha : Canonical (H T h κ e μ) omega y a)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) (x : G) :
    a.1.1 x = xdot T (2*h)⁻¹ (coeff κ) y.1.1 y.1.2 x := by
  let u := fun s : ℝ => y + s • a
  have h0 : u 0 = y := by simp [u]
  have hpath : HasDerivAt u a 0 := by
    simpa [u] using! (((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add y)
  have b := tube_of_inside T h u U 0 (h0.symm ▸ hy)
  have good (x : G) := U.good _ (b.chart x)
  have hH := gravitational_law T h κ e μ hh he u a 0 hpath (by rw [h0]; exact ha) good
  have hc := canonical_of_variation T (2*h)⁻¹ (coeff κ) (wave κ)
    (matter T h e μ (u 0).2) (config u) (moment u) 0 hH
    (fun i => Physical.coeff_regular κ _ (good i).1 (good i).2)
    (fun i => stress_regular T h e μ _ i _ (good i).1)
    (fun i => Physical.wave_gauge_regular κ _ (good i).1 (good i).2)
    (fun i => symbols _ (b.chart i))
  have hd : HasDerivAt (fun s => config u s x) (a.1.1 x) 0 :=
    line_derivative (y.1.1 x) (a.1.1 x)
  have hu := hd.unique (hc.qrate x)
  simpa only [config, moment, h0] using hu


private theorem configWork_bound (U : Region) (y z w : Phase G) {C K : ℝ}
    (ctrl : Control (mat e μ) U.S C)
    (hy : Inside T h U y) (hz : Inside T h U z)
    (hw : ∀ x, ‖w.1.1 x‖ ≤ K * localError T h y z x) :
    |configWork T h e μ y w - configWork T h e μ z w| ≤ C * K * defectSq T h (y-z) := by
  unfold configWork defectSq mass
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  let A := grad (mat e μ) (slots (base h) (J T h) y x) -
    grad (mat e μ) (slots (base h) (J T h) z x)
  have ha : ‖A‖ ≤ C * localError T h y z x := by
    rw [← slots_sub_norm]
    exact ctrl.lip _ (hy x) _ (hz x)
  change |A (testX (w.1.1 x))| ≤ C * K * localError T h y z x ^ 2
  rw [← Real.norm_eq_abs]
  refine (A.le_opNorm _).trans ?_
  rw [norm_testX]
  refine (mul_le_mul ha (hw x) (norm_nonneg _) ((norm_nonneg _).trans ha)).trans ?_
  exact le_of_eq (by ring)

private theorem combine_power {p w C K D L E : ℝ}
    (hc : 0 ≤ C) (hk : 0 ≤ K) (hd : 0 ≤ D) (he : 0 ≤ E)
    (hp : |p| ≤ C * ((L + 1) * D + E)) (hw : |w| ≤ C * K * D) :
    |p + w| ≤ C * (|L| + 1 + K) * (D + E) := by
  refine (abs_add_le _ _).trans ?_
  have hL := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self L) hd) hc
  have he' : 0 ≤ C * (|L| + K) * E := by positivity
  linarith only [hp, hw, hL, he']

/-- The constant is chosen before the grid. The reference tangent d
enters through a bounded observation and its defect from the vector b. -/
theorem matter_absolute_rate (U : Region) (κ e μ L : ℝ)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (t : ℝ) (a b d : Phase G),
      h ≠ 0 → e ≠ 0 → Inside T h U (u t) → Inside T h U (v t) →
      HasDerivAt u a t → HasDerivAt v d t →
      Canonical (H T h κ e μ) omega (u t) a → Canonical (H T h κ e μ) omega (v t) b →
      (∀ x, ‖J T h x d‖ ≤ L) →
      ∃ p : ℝ, HasDerivAt (fun s => relative (mat e μ) (base h) (J T h) (u s) (v s)) p t ∧
        |p| ≤ C * (defectSq T h (u t-v t) + defectSq T h (d-b)) := by
  obtain ⟨C,ctrl⟩ := mat_control U e μ
  obtain ⟨K,hK,hlip⟩ := config_velocity U κ
  have hC := ctrl.nonneg
  refine ⟨C * (|L| + 1 + K), by positivity, ?_⟩
  intro G _ T h u v t a b d hh he hx hy hu hv ha hb hd
  have hr := derivative_with_work (mat e μ) (base h) (J T h) b hu hv ctrl hx hy
  rw [cancel_work T h κ e μ U (u t) (v t) a b hh he hx hy ha hb] at hr
  have hw (x : G) : ‖(a-b).1.1 x‖ ≤ K * localError T h (u t) (v t) x := by
    change ‖a.1.1 x - b.1.1 x‖ ≤ _
    rw [canonical_config T h κ e μ U (u t) a hh he hx ha symbols x,
      canonical_config T h κ e μ U (v t) b hh he hy hb symbols x]
    exact hlip T h _ _ hx hy x
  refine ⟨_, hr, ?_⟩
  exact combine_power hC hK
    (show 0 ≤ defectSq T h (u t-v t) from sum_nonneg fun _ _ => sq_nonneg _)
    (show 0 ≤ defectSq T h (d-b) from sum_nonneg fun _ _ => sq_nonneg _)
    (power_bound (mat e μ) (base h) (J T h) ctrl hx hy hd)
    (configWork_bound T h e μ U (u t) (v t) (a-b) ctrl hx hy hw)

theorem matter_differential (U : Region) (κ e μ L : ℝ)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (t : ℝ) (a b d : Phase G),
      h ≠ 0 → e ≠ 0 → Inside T h U (u t) → Inside T h U (v t) →
      HasDerivAt u a t → HasDerivAt v d t →
      Canonical (H T h κ e μ) omega (u t) a → Canonical (H T h κ e μ) omega (v t) b →
      (∀ x, ‖J T h x d‖ ≤ L) →
      ∃ p : ℝ, HasDerivAt (fun s => relative (mat e μ) (base h) (J T h) (u s) (v s)) p t ∧
        p ≤ C * (defectSq T h (u t-v t) + defectSq T h (d-b)) := by
  obtain ⟨C,hC,h⟩ := matter_absolute_rate U κ e μ L symbols
  refine ⟨C,hC,?_⟩
  intro G _ T mesh u v t a b d hh he hx hy hu hv ha hb hd
  obtain ⟨p,hp,hbound⟩ := h T mesh u v t a b d hh he hx hy hu hv ha hb hd
  exact ⟨p,hp,(le_abs_self p).trans hbound⟩

#print axioms canonical_config
#print axioms matter_absolute_rate
#print axioms matter_differential
end EMKG.Full
