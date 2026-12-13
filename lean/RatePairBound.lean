import RateWeak

/-! A spatial pairing of smooth coefficients with the four primary momenta
is controlled by the monitor. The pointwise-in-time estimate is independent
of a Hamiltonian evolution law and of any constraint propagation claim. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Filter MeasureTheory
open scoped ContDiff Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def primaryPair (f : Fields) (a : Scalar) (b : Axis → Scalar) : ℝ → ℝ :=
  spatialIntegral (fun z => a z * πN f z + ∑ i, b i z * πB f i z)

variable {f : Fields} {a : Scalar} {b : Axis → Scalar}

private theorem integral_left_mul (u : Scalar) (r t : ℝ) :
    spatialIntegral (fun z => r * u z) t = r * spatialIntegral u t := by
  simp only [spatialIntegral,integral_const_mul]

/-- Cauchy-Schwarz, with no division by the potentially zero monitor. -/
theorem primary_cauchy (hf : RegularFields f) (ha : ContDiff ℝ ∞ a)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (t : ℝ) :
    (primaryPair f a b t)^2 ≤ spatialIntegral (squares a b) t * monitor f t := by
  let L : Scalar := fun z => a z * πN f z + ∑ i, b i z * πB f i z
  have C : Continuous L := ((ha.mul (πN_smooth hf)).add
    (ContDiff.sum (s:=Finset.univ) fun i _ => (hb i).mul (πB_smooth hf i))).continuous
  have N : Continuous (squares (πN f) (πB f)) :=
    (squares_smooth (πN_smooth hf) (πB_smooth hf)).continuous
  have U := (squares_smooth ha hb).continuous
  have E (r : ℝ) : 0 ≤ spatialIntegral (squares a b) t * (r*r) +
      (2*primaryPair f a b t)*r + monitor f t := by
    have B : Continuous (fun z => (r*r) * squares a b z) := continuous_const.mul U
    have A : Continuous (fun z => (2*r) * L z) := continuous_const.mul C
    have Q : Continuous (fun z => (r*r)*squares a b z + (2*r)*L z) := B.add A
    have H : 0 ≤ spatialIntegral (fun z => (r*r)*squares a b z + (2*r)*L z +
        squares (πN f) (πB f) z) t := by
      apply integral_nonneg
      intro x
      have Z := squares_nonneg (fun z => r*a z + πN f z)
        (fun i z => r*b i z + πB f i z) (t,x)
      apply Z.trans_eq
      simp only [L,squares,Fin.sum_univ_three]
      ring
    rw [spatialIntegral_add Q N,spatialIntegral_add B A,integral_left_mul,integral_left_mul] at H
    change 0 ≤ spatialIntegral (squares a b) t * (r*r) +
      (2*spatialIntegral L t)*r + spatialIntegral (squares (πN f) (πB f)) t
    linarith only [H]
  have D := discrim_le_zero E
  unfold discrim at D
  linarith only [D]

theorem pair_bound (hf : RegularFields f) (ha : ContDiff ℝ ∞ a)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, (primaryPair f a b t)^2 ≤ C * monitor f t := by
  have K : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  have H : Continuous (spatialIntegral (squares a b)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (spatialIntegral_time (squares_smooth ha hb) t).continuousAt
  obtain ⟨C,B⟩ := K.exists_bound_of_continuousOn H.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t ht
  have U := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (B t ht))
  exact (primary_cauchy hf ha hb t).trans
    (mul_le_mul_of_nonneg_right (U.trans (le_max_left _ _))
      (integral_nonneg (fun _ => squares_nonneg _ _ _)))

variable {g : ℝ → ℝ} {T : ℝ}

/-- Even an inverse-time factor in the residual is allowed on a
test-dependent set of times accumulating at zero from the right. -/
theorem controlled_scaled (hf : RegularFields f) (ha : ContDiff ℝ ∞ a)
    (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (E : ∃ᶠ t in 𝓝[>] (0:ℝ), t * g t = primaryPair f a b t) : Controlled f g := by
  obtain ⟨C,hC,B⟩ := pair_bound hf ha hb
  refine ⟨C,hC,?_⟩
  have H : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  exact (E.and_eventually H).mono fun t ht => by
    rw [ht.1]
    exact B t (Ioc_subset_Icc_self ht.2)

theorem controlled_pair (hf : RegularFields f) (ha : ContDiff ℝ ∞ a)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (ht : 0 < T)
    (E : ∀ t ∈ Icc 0 T, g t = primaryPair f a b t) : Controlled f g := by
  obtain ⟨C,hC,B⟩ := pair_bound hf ha hb
  refine ⟨C,hC,Eventually.frequently ?_⟩
  filter_upwards [Ioc_mem_nhdsGT ht,Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t h u
  rw [E t (Ioc_subset_Icc_self h),mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ u.1.le u.2)).trans
    (B t (Ioc_subset_Icc_self u))

#print axioms primary_cauchy
#print axioms pair_bound
#print axioms controlled_scaled
#print axioms controlled_pair
end EMKG.Full.Geometry.Charged.Jets.ADM
