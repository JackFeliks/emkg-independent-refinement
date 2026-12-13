import MatterCore

/-!
First exit for the full, unnormalized sum of observed squared errors.
A closed buffer about each reference jet turns a non-strict estimate at
all preceding times into membership of the numerical trajectory. The
conditional strict estimate then rules out a first contact.
-/
noncomputable section
namespace EMKG.Full
open Set Relative
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

/-- Continuity and a strict improvement on closed prefixes imply a strict
bound on the whole interval. The set of candidate exit times is compact. -/
theorem first_contact (F : ℝ → ℝ) (τ b : ℝ) (hc : ContinuousOn F (Icc 0 τ))
    (h₀ : F 0 < b)
    (hi : ∀ t ∈ Icc 0 τ, (∀ s ∈ Icc 0 t, F s ≤ b) → F t < b) :
    ∀ t ∈ Icc 0 τ, F t < b := by
  intro t ht
  by_contra! hbad
  let K := Icc 0 τ ∩ F ⁻¹' Ici b
  have hk : IsCompact K := hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc b
  have hn : K.Nonempty := ⟨t, ht, hbad⟩
  obtain ⟨u, hu, hmin⟩ := hk.exists_isMinOn hn continuousOn_id
  have hprefix (s : ℝ) (hs : s ∈ Icc 0 u) : F s ≤ b := by
    by_contra! hs'
    have hsub : Icc (0 : ℝ) s ⊆ Icc 0 τ := Icc_subset_Icc le_rfl (hs.2.trans hu.1.2)
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc hs.1 (hc.mono hsub)
      (show b ∈ Icc (F 0) (F s) from ⟨h₀.le, hs'.le⟩)
    have hle : u ≤ w := isMinOn_iff.mp hmin w ⟨hsub hw, hw'.ge⟩
    have hws : w = s := le_antisymm hw.2 (hs.2.trans hle)
    exact hs'.ne (hws ▸ hw'.symm)
  exact (not_lt.mpr (show b ≤ F u from hu.2)) (hi u hu.1 hprefix)

/-- Conversion from the square root of the mean to the unnormalized sum.
The population n is a real number so a grid cardinality can be cast once. -/
theorem mean_to_tube (D n C h δ : ℝ) (hn : 0 < n)
    (he : √(D / n) ≤ C * h ^ 2) (hsmall : C ^ 2 * (n * h ^ 4) < δ ^ 2) :
    D < δ ^ 2 := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt'] at hsq
  have hu := (div_le_iff₀ hn).mp ((le_max_left _ _).trans hsq)
  exact (hu.trans_eq (by ring : (C * h ^ 2) ^ 2 * n = C ^ 2 * (n * h ^ 4))).trans_lt hsmall

theorem mean_to_tube_threshold (D n C h δ : ℝ) (hn : 0 < n)
    (he : √(D / n) ≤ C * h ^ 2) (hsmall : n * h ^ 4 < δ ^ 2 / (C ^ 2 + 1)) :
    D < δ ^ 2 := by
  apply mean_to_tube D n C h δ hn he
  rw [lt_div_iff₀ (by positivity : 0 < C ^ 2 + 1)] at hsmall
  linarith only [hsmall, show 0 ≤ n * h ^ 4 by positivity]

/-- On a three-dimensional grid a uniform bound V on the population
times h³ gives an explicit linear smallness condition on h. -/
theorem three_dimensional_threshold (n C h δ V : ℝ) (hh : 0 ≤ h) (hV : 0 < V)
    (hvol : n * h ^ 3 ≤ V) (hsize : h < δ ^ 2 / ((C ^ 2 + 1) * V)) :
    n * h ^ 4 < δ ^ 2 / (C ^ 2 + 1) := by
  rw [← div_div] at hsize
  rw [lt_div_iff₀ hV] at hsize
  calc
    n * h ^ 4 = h * (n * h ^ 3) := by ring
    _ ≤ h * V := mul_le_mul_of_nonneg_left hvol hh
    _ < _ := hsize

variable {G : Type} [Fintype G]

theorem defect_continuousOn (T : Shifts G) (h : ℝ) (u v : ℝ → Phase G)
    (τ : ℝ) (hu : ContinuousOn u (Icc 0 τ)) (hv : ContinuousOn v (Icc 0 τ)) :
    ContinuousOn (fun s => defectSq T h (u s - v s)) (Icc 0 τ) := by
  unfold defectSq mass
  apply continuousOn_finsetSum
  intro x _
  exact (((J T h x).continuous.comp_continuousOn (hu.sub hv)).norm).pow 2

/-- A single site contributes a nonnegative summand of the total defect.
There is no inverse estimate with a derivative-dependent mesh factor. -/
theorem inside_of_defect (T : Shifts G) (h : ℝ) (U : Region) (y z : Phase G)
    (δ : ℝ) (hδ : 0 < δ)
    (hbuf : ∀ x, ∀ w : Jet, ‖w - slots (base h) (J T h) z x‖ ≤ δ → w ∈ U.S)
    (he : defectSq T h (y - z) ≤ δ ^ 2) :
    Inside T h U y := by
  intro x
  apply hbuf x
  rw [slots_sub_norm]
  have hs : ‖J T h x (y - z)‖ ^ 2 ≤ defectSq T h (y - z) :=
    Finset.single_le_sum (f := fun i => ‖J T h i (y - z)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  exact le_of_sq_le_sq (hs.trans he) hδ.le

theorem tube_bootstrap (T : Shifts G) (h : ℝ) (U : Region) (u v : ℝ → Phase G)
    (τ δ : ℝ) (hδ : 0 < δ) (hu : ContinuousOn u (Icc 0 τ)) (hv : ContinuousOn v (Icc 0 τ))
    (hbuf : ∀ s ∈ Icc 0 τ, ∀ x, ∀ z : Jet,
      ‖z - slots (base h) (J T h) (v s) x‖ ≤ δ → z ∈ U.S)
    (hinit : defectSq T h (u 0 - v 0) < δ ^ 2)
    (hstep : ∀ t ∈ Icc 0 τ, (∀ s ∈ Icc 0 t, Inside T h U (u s)) →
      defectSq T h (u t - v t) < δ ^ 2) :
    ∀ t ∈ Icc 0 τ, Inside T h U (u t) := by
  have strict := first_contact (fun s => defectSq T h (u s - v s)) τ (δ ^ 2)
    (defect_continuousOn T h u v τ hu hv) hinit (by
      intro t ht hp
      apply hstep t ht
      intro s hs
      exact inside_of_defect T h U (u s) (v s) δ hδ (hbuf s ⟨hs.1, hs.2.trans ht.2⟩) (hp s hs))
  exact fun t ht => inside_of_defect T h U _ _ δ hδ (hbuf t ht) (strict t ht).le

/-- The conditional estimate is stated directly in the mesh-mean norm.
The same smallness test on the grid also suffices at the initial time. -/
theorem tube_bootstrap_mean [Nonempty G] (T : Shifts G) (h : ℝ) (U : Region)
    (u v : ℝ → Phase G) (τ δ C : ℝ) (hδ : 0 < δ)
    (hu : ContinuousOn u (Icc 0 τ)) (hv : ContinuousOn v (Icc 0 τ))
    (hbuf : ∀ s ∈ Icc 0 τ, ∀ x, ∀ z : Jet,
      ‖z - slots (base h) (J T h) (v s) x‖ ≤ δ → z ∈ U.S)
    (hsmall : (Fintype.card G : ℝ) * h ^ 4 < δ ^ 2 / (C ^ 2 + 1))
    (hinit : √(defectSq T h (u 0 - v 0) / (Fintype.card G : ℝ)) ≤ C * h ^ 2)
    (hstep : ∀ t ∈ Icc 0 τ, (∀ s ∈ Icc 0 t, Inside T h U (u s)) →
      √(defectSq T h (u t - v t) / (Fintype.card G : ℝ)) ≤ C * h ^ 2) :
    ∀ t ∈ Icc 0 τ, Inside T h U (u t) ∧
      √(defectSq T h (u t - v t) / (Fintype.card G : ℝ)) ≤ C * h ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have bound := tube_bootstrap T h U u v τ δ hδ hu hv hbuf
    (mean_to_tube_threshold _ _ _ _ _ hn hinit hsmall)
    (fun t ht hp => mean_to_tube_threshold _ _ _ _ _ hn (hstep t ht hp) hsmall)
  exact fun t ht => ⟨bound t ht, hstep t ht (fun s hs => bound s ⟨hs.1, hs.2.trans ht.2⟩)⟩

#print axioms first_contact
#print axioms mean_to_tube
#print axioms mean_to_tube_threshold
#print axioms three_dimensional_threshold
#print axioms inside_of_defect
#print axioms tube_bootstrap
#print axioms tube_bootstrap_mean
end EMKG.Full
