import ActualSmooth

/-! Simultaneous control of the three translated comparisons. A defect of
one comparison may depend on all three endpoint errors. Sum the positive
energies before iteration, keeping the offset at the cubic spatial scale. -/

noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative Repair.JetVariation Finset
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

private theorem three_steps {k D P Z : ℝ} (hk : 0 ≤ k) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (u v a b : Fin 3 → ℝ)
    (step : ∀ i, v i - u i ≤ k*D*(a i + b i + P*(Z+(∑ j, a j)+∑ j, b j))) :
    (∑ i, v i) - (∑ i, u i) ≤ k*(D*(1+3*P))*((∑ i, a i)+(∑ i, b i)+Z) := by
  rw [← sum_sub_distrib]
  refine (sum_le_sum (fun i _ => step i)).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [mul_nonneg (mul_nonneg hk hD) hZ]

private theorem three_track {N : ℕ} {c B D k A P m τ T : ℝ}
    (E F : ℕ → Fin 3 → ℝ)
    (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D) (hk : 0 ≤ k)
    (hP : 0 ≤ P) (hm : 0 < m) (hτ : 0 ≤ τ)
    (small : k*(D*(1+3*P)/c + D*(1+3*P)*1) ≤ 1/2) (time : (N:ℝ)*k ≤ T)
    (nn : ∀ i a, 0 ≤ F i a)
    (eqv : ∀ i ≤ N, ∀ a, c * F i a ≤ E i a ∧ E i a ≤ B * F i a)
    (initial : ∀ a, F 0 a ≤ (A*τ)^2*m)
    (steps : ∀ i < N, ∀ a, E (i+1) a - E i a ≤
      k*D*(F i a + F (i+1) a + P*(m*τ^2+(∑ j, F i j)+∑ j, F (i+1) j))) :
    ∀ i ≤ N, ∀ a, Real.sqrt (F i a / m) ≤ rmsFactor c B (D*(1+3*P)) (3*A^2) 1 T * τ := by
  have lower (i : ℕ) (hi : i ≤ N) : c*(∑ a, F i a) ≤ ∑ a, E i a := by
    rw [mul_sum]
    exact sum_le_sum fun a _ => (eqv i hi a).1
  have upper : (∑ a, E 0 a) ≤ B*(∑ a, F 0 a) := by
    rw [mul_sum]
    exact sum_le_sum fun a _ => (eqv 0 (Nat.zero_le _) a).2
  have init : (∑ a, F 0 a) ≤ 3*A^2*m*τ^2 := by
    refine (sum_le_sum fun a _ => initial a).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have H := iterate_rms_all (F := fun i => ∑ a, F i a) (E := fun i => ∑ a, E i a)
    (A := 3*A^2) (P := 1) (D := D*(1+3*P)) hc hB (by positivity) hk (by positivity)
    zero_le_one hm hτ small time (fun i _ => sum_nonneg fun a _ => nn i a)
    lower upper init (fun i hi => by
      rw [one_mul]
      exact three_steps hk hD (by positivity) _ _ _ _ (steps i hi))
  intro i hi a
  exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (single_le_sum (f := F i) (fun j _ => nn i j) (mem_univ a)) hm.le)).trans (H i hi)

theorem triple_track (U : Region) (κ e μ T L A P : ℝ)
    (hk : κ ≠ 0) (he : e ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hP : 0 ≤ P) :
    ∃ η δ R : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ R ∧
    ∀ {n N : ℕ} (h k : ℝ) (x : ℕ → Phase (Grid n)) (q : Fin 3 → ℕ → Phase (Grid n)),
      0 < h → h ≤ η → 0 < k → k ≤ δ → (N:ℝ)*k ≤ T →
      (∀ i ≤ N, Inside (moves n) h U (x i)) → (∀ a, ∀ i ≤ N, Inside (moves n) h U (q a i)) →
      (∀ i < N, Update (moves n) h κ e μ k (x i) (x (i+1))) →
      (∀ a, observedRms (moves n) h (x 0-q a 0) ≤ A*h^3) →
      (∀ i < N, ∀ a, Compare (moves n) h κ e μ L k
        (P * ((Fintype.card (Grid n):ℝ)*(h^3)^2 + (∑ j, defectSq (moves n) h (x i - q j i)) +
          ∑ j, defectSq (moves n) h (x (i+1) - q j (i+1)))) (q a i) (q a (i+1))) →
      ∀ i ≤ N, ∀ a, observedRms (moves n) h (x i-q a i) ≤ R*h^3 := by
  obtain ⟨η,c,B,K,W,D,hη,hc,hB,hD,eqv,cost⟩ :=
    uncapped U κ e μ L hk he hp ht (Length.hamiltonian_split U κ e μ he L hL)
  let Y := D*(1+3*P)/c + D*(1+3*P)*1
  have hY : 0 ≤ Y := by unfold Y; positivity
  refine ⟨η,(1/2)/(1+Y),rmsFactor c B (D*(1+3*P)) (3*A^2) 1 T,
    hη, by positivity, Real.sqrt_nonneg _, ?_⟩
  intro n N h k x q hh sh kpos sk time hx hq upd init cmp
  have ki : k*Y ≤ 1/2 := by
    have H := (le_div_iff₀ (show 0 < 1+Y by positivity)).mp sk
    linarith only [H,kpos]
  have small : |h| ≤ η := by rwa [abs_of_pos hh]
  refine three_track (A := A) (P := P) (D := D) (m := Fintype.card (Grid n)) (τ := h^3)
    (fun i a => val (moves n) h κ e μ K W (x i) (q a i))
    (fun i a => defectSq (moves n) h (x i-q a i))
    hc hB hD kpos.le hP (by positivity) (by positivity) ki time
    (fun _ _ => obs_nonneg _ _ _)
    (fun i hi a => eqv _ _ _ _ small (hx i hi) (hq a i hi)) ?_ ?_
  · intro a
    exact (observed_sq_iff _ _ _ (by positivity : 0 ≤ A*h^3)).mp (init a)
  · intro i hi a
    exact cost (moves n) h k _ _ _ _ _ small hh.ne' kpos.le (moves_commute n)
      (hx i hi.le) (hx _ hi) (hq a i hi.le) (hq a _ hi) (upd i hi) (cmp i hi a)

#print axioms triple_track
end EMKG.Full.Selector
