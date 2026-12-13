import MatterRate

/-!
# Lifting the reference defect through the gravitational change of variables

The local readout depends on the observation at one site. Its tangent is
compared with the tangent of an affine path at the Hamiltonian velocity,
at the same state. The principal terms therefore cancel with their actual
variable coefficients. Only the derivative of the local readout acts on
the observed defect. No bound on a grid differentiation operator occurs.
-/

noncomputable section
namespace EMKG.Full
open Relative Repair.JetVariation Repair.Wave Finset
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

private abbrev Channel := Option (I × Bool)

private def vectorSlot (κ : ℝ) (c : Channel) (j : Jet) : V :=
  match c with
  | none => reducedJet κ j
  | some (i,true) => j.2.1.2.2.1 i
  | some (i,false) => j.2.1.2.2.2 i

private def scalarSlot (κ : ℝ) (k : Fin 10) (c : Channel) (j : Jet) : ℝ :=
  (EuclideanSpace.proj k : V →L[ℝ] ℝ) (vectorSlot κ c j)

private theorem slot_regular (κ : ℝ) (k : Fin 10) (c : Channel) (j : Jet) (hj : Domain j) :
    ContDiffAt ℝ 1 (scalarSlot κ k c) j := by
  have H : ContDiffAt ℝ 1 (fun z : Jet => z) j := contDiffAt_id
  have h : ContDiffAt ℝ 1 (vectorSlot κ c) j := by
    rcases c with _|⟨i,_|_⟩
    · exact reducedJet_order 1 κ j hj
    · exact contDiffAt_pi.mp H.snd.fst.snd.snd.snd i
    · exact contDiffAt_pi.mp H.snd.fst.snd.snd.fst i
  exact (EuclideanSpace.proj k : V →L[ℝ] ℝ).contDiff.contDiffAt.comp j h

private theorem slot_bound (U : Region) (κ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k : Fin 10) (c : Channel) (j : Jet), j ∈ U.S →
      ‖fderiv ℝ (scalarSlot κ k c) j‖ ≤ B := by
  choose D hD using fun k c => U.hc.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ (scalarSlot κ k c)) U.S from fun j hj =>
      ((slot_regular κ k c j (U.hs _ hj)).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  obtain ⟨B,hB⟩ := Finite.exists_le (fun z : Fin 10 × Channel => D z.1 z.2)
  exact ⟨max 0 B, le_max_left _ _, fun k c j hj =>
    (hD k c j hj).trans ((hB (k,c)).trans (le_max_right _ _))⟩

variable {G : Type} [Fintype G] (T : Shifts G) (h κ e μ : ℝ)

private def evaluate (c : Channel) (w : State G) (x : G) : ℝ :=
  match c with
  | none => w.w x
  | some (i,true) => w.y i x
  | some (i,false) => w.z i x

omit [Fintype G] in
private theorem evaluate_rate {f : ℝ → State G} {w : State G} {t : ℝ}
    (hf : EvolutionAt f w t) (c : Channel) (x : G) :
    HasDerivAt (fun s => evaluate c (f s) x) (evaluate c w x) t := by
  rcases c with _|⟨i,_|_⟩
  · exact hf.w x
  · exact hf.z i x
  · exact hf.y i x

omit [Fintype G] in
private theorem evaluate_difference (a : ℝ) (m : Metric G) (β : Shift G) (w f g : State G)
    (c : Channel) (x : G) :
    evaluate c (rhs T a m β w f) x - evaluate c (rhs T a m β w g) x =
      evaluate c (difference f g) x := by
  rcases c with _|⟨i,_|_⟩ <;> simp only [evaluate, rhs, difference, add_sub_add_left_eq_sub]

private theorem readout_eq (v : ℝ → Phase G) (s : ℝ) (k : Fin 10) (c : Channel) (x : G) :
    evaluate c (readout T h κ v s k) x = scalarSlot κ k c (slots (base h) (J T h) (v s) x) := by
  rw [slots_eq]
  rcases c with _|⟨i,_|_⟩ <;> rfl

private theorem through_state (U : Region) (v : ℝ → Phase G) (t : ℝ) (b : Phase G)
    (hh : h ≠ 0) (he : e ≠ 0) (ht : Commuting T) (hv : Inside T h U (v t))
    (hb : Canonical (H T h κ e μ) omega (v t) b)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ w : ℝ → Phase G, w 0 = v t ∧ HasDerivAt w b 0 ∧
      ∀ k, EvolutionAt (fun s => readout T h κ w s k)
        (rhs T (2*h)⁻¹ (speed κ v t) (drift κ v t) (readout T h κ v t k)
          (rawSource T h κ e μ (v t) k)) 0 := by
  let w := fun s : ℝ => v t + s • b
  have h0 : w 0 = v t := by simp [w]
  have hw : HasDerivAt w b 0 := by
    simpa [w] using! (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add (v t))
  have a := tube_of_inside T h w U 0 (h0.symm ▸ hv)
  have good (x : G) := U.good _ (a.chart x)
  have hH := gravitational_law T h κ e μ hh he w b 0 hw (by rw [h0]; exact hb) good
  have hc := canonical_of_variation T (2*h)⁻¹ (coeff κ) (wave κ)
    (matter T h e μ (w 0).2) (config w) (moment w) 0 hH
    (fun x => Physical.coeff_regular κ _ (good x).1 (good x).2)
    (fun x => stress_regular T h e μ _ x _ (good x).1)
    (fun x => Physical.wave_gauge_regular κ _ (good x).1 (good x).2)
    (fun x => symbols _ (a.chart x))
  refine ⟨w,h0,hw,?_⟩
  intro k
  have hr := canonical_evolution T (2*h)⁻¹ (coeff κ) (wave κ)
    (matter T h e μ (w 0).2) (config w) (moment w) 0 (EuclideanSpace.proj k) ht hc
  change EvolutionAt (fun s => readout T h κ w s k)
    (rhs T (2*h)⁻¹ (speed κ w 0) (drift κ w 0) (readout T h κ w 0 k)
      (rawSource T h κ e μ (w 0) k)) 0 at hr
  simpa only [speed, drift, readout, waveState, config, moment, h0] using hr


private theorem tangent_difference {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (f : E → ℝ) (o : E) (D : P →L[ℝ] E)
    {v w : ℝ → P} {t : ℝ} {d b : P} {p q : ℝ}
    (h0 : w 0 = v t) (hd : HasDerivAt v d t) (hb : HasDerivAt w b 0)
    (hf : ContDiffAt ℝ 1 f (o + D (v t)))
    (hv : HasDerivAt (fun s => f (o + D (v s))) p t)
    (hw : HasDerivAt (fun s => f (o + D (w s))) q 0) :
    p - q = fderiv ℝ f (o + D (v t)) (D (d-b)) := by
  have H := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hv' := H.comp_hasDerivAt t ((D.hasFDerivAt.comp_hasDerivAt t hd).const_add o)
  have hw' := H.comp_hasDerivAt_of_eq 0 ((D.hasFDerivAt.comp_hasDerivAt 0 hb).const_add o)
    (by simp only [Function.comp_apply, h0])
  rw [hv.unique hv', hw.unique hw', map_sub, map_sub]

private theorem residual_component (v w : ℝ → Phase G) (t : ℝ) (b d : Phase G)
    (g : Fin 10 → State G) (k : Fin 10)
    (h0 : w 0 = v t) (hd : HasDerivAt v d t) (hb : HasDerivAt w b 0)
    (hv : EvolutionAt (fun s => readout T h κ v s k)
      (rhs T (2*h)⁻¹ (speed κ v t) (drift κ v t) (readout T h κ v t k) (g k)) t)
    (hw : EvolutionAt (fun s => readout T h κ w s k)
      (rhs T (2*h)⁻¹ (speed κ v t) (drift κ v t) (readout T h κ v t k)
        (rawSource T h κ e μ (v t) k)) 0)
    (x : G) (c : Channel) (hx : Domain (slots (base h) (J T h) (v t) x)) :
    evaluate c (difference (g k) (rawSource T h κ e μ (v t) k)) x =
      fderiv ℝ (scalarSlot κ k c) (slots (base h) (J T h) (v t) x) (J T h x (d-b)) := by
  have h₁ := evaluate_rate hv c x
  have h₂ := evaluate_rate hw c x
  simp_rw [readout_eq] at h₁ h₂
  rw [← evaluate_difference T (2*h)⁻¹ (speed κ v t) (drift κ v t) (readout T h κ v t k)]
  exact tangent_difference (scalarSlot κ k c) (base h) (J T h x)
    h0 hd hb (slot_regular _ _ _ _ hx) h₁ h₂

/-- The configuration residual is precisely the first component of
the original phase-space defect. -/
theorem config_defect (U : Region) (v : ℝ → Phase G) (r : ℝ → G → V)
    (t : ℝ) (b d : Phase G) (hh : h ≠ 0) (he : e ≠ 0)
    (hv : Inside T h U (v t)) (hd : HasDerivAt v d t)
    (hb : Canonical (H T h κ e μ) omega (v t) b)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X)
    (hr : ∀ x, HasDerivAt (fun s => config v s x)
      (xdot T (2*h)⁻¹ (coeff κ) (config v t) (moment v t) x + r t x) t) (x : G) :
    r t x = d.1.1 x - b.1.1 x := by
  have dg : HasDerivAt (fun s => (v s).1) d.1 t :=
    (ContinuousLinearMap.fst ℝ (Grav G) (Repair.Midpoint.Gauge.State G)).hasFDerivAt.comp_hasDerivAt t hd
  have dx : HasDerivAt (config v) d.1.1 t :=
    (ContinuousLinearMap.fst ℝ (G → V) (G → V)).hasFDerivAt.comp_hasDerivAt t dg
  have E := (hasDerivAt_pi.mp dx x).unique (hr x)
  rw [E, canonical_config T h κ e μ U (v t) b hh he hv hb symbols x]
  exact (add_sub_cancel_left _ _).symm

private theorem sum_channels (f : Fin 10 → State G) (B : ℝ) (a : G → ℝ)
    (hb : ∀ k c x, |evaluate c (f k) x| ≤ B * a x) :
    (∑ k, normSq (f k)) ≤ 70 * B^2 * ∑ x, a x ^ 2 := by
  let A := B^2 * ∑ x, a x ^ 2
  have hpart (k : Fin 10) (c : Channel) :
      Repair.Energy.mass (fun x => evaluate c (f k) x) ≤ A := by
    unfold A Repair.Energy.mass
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    have h₀ := pow_le_pow_left₀ (abs_nonneg _) (hb k c x) 2
    rw [sq_abs, mul_pow] at h₀
    exact h₀
  have hone (k : Fin 10) : normSq (f k) ≤ 7 * A := by
    unfold normSq
    refine (add_le_add (add_le_add (hpart k none)
      (sum_le_sum (s := univ) (fun i _ => hpart k (some (i,true)))))
      (sum_le_sum (s := univ) (fun i _ => hpart k (some (i,false))))).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  refine (sum_le_sum (s := univ) (fun k _ => hone k)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, A]
  exact le_of_eq (by ring)


/-- The two apparent residuals of the transformed gravitational system
are controlled by the original, observed Hamiltonian residual. The
constant is chosen before the grid, spacing, reference path and time. -/
theorem reference_lift (U : Region) (κ e μ : ℝ)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (v : ℝ → Phase G) (g : ℝ → Fin 10 → State G) (r : ℝ → G → V)
      (L t : ℝ) (b d : Phase G), h ≠ 0 → e ≠ 0 → Commuting T →
      Inside T h U (v t) → HasDerivAt v d t → Canonical (H T h κ e μ) omega (v t) b →
      Reference T h κ v g L t →
      (∀ x, HasDerivAt (fun s => config v s x)
        (xdot T (2*h)⁻¹ (coeff κ) (config v t) (moment v t) x + r t x) t) →
      residualSq T h κ e μ v g t + (∑ x, ‖r t x‖^2) ≤ C * defectSq T h (d-b) := by
  obtain ⟨B,_,hB⟩ := slot_bound U κ
  refine ⟨70*B^2+1, by positivity, ?_⟩
  intro G _ T h v g r L t b d hh he ht hx hd hb href hr
  obtain ⟨w,h0,hw,hcanon⟩ := through_state T h κ e μ U v t b hh he ht hx hb symbols
  rw [add_mul, one_mul]
  apply add_le_add
  · apply sum_channels (fun k => difference (g t k) (rawSource T h κ e μ (v t) k)) B
      (fun x => ‖J T h x (d-b)‖)
    intro k c x
    rw [residual_component T h κ e μ v w t b d (g t) k h0 hd hw (href.2 k)
      (hcanon k) x c (U.hs _ (hx x)), ← Real.norm_eq_abs]
    exact ((fderiv ℝ (scalarSlot κ k c) (slots (base h) (J T h) (v t) x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB k c _ (hx x)) (norm_nonneg _))
  · unfold defectSq mass
    apply sum_le_sum
    intro x _
    rw [config_defect T h κ e μ U v r t b d hh he hx hd hb symbols hr x]
    exact pow_le_pow_left₀ (norm_nonneg _) (X_le_local T h d b x) 2

#print axioms config_defect
#print axioms reference_lift
end EMKG.Full
