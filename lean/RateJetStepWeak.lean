import RateJetStep

/-! Initial coefficients of the actual spatially smeared expressions.
Tests are frozen in time. Their spatial dependence is unrestricted.
The hypothesis never asks for a positive-time identity. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set ConstraintContact
variable {κ e μ T : ℝ} {f b : Fields} {k start : ℕ}

def freezeTest (s : Scalar) (z : SpaceTime) := s (0,z.2)

theorem frozen_test {s : Scalar} (S : Test s) : Test (freezeTest s) :=
  test (S.left.comp (contDiff_const.prodMk contDiff_snd))
    (fun _ x y h => S.periodic trivial 0 x y h)

/-- The time derivatives all fall on the residual. -/
theorem frozen_pair {s u : Scalar} (S : Test s) (U : Test u) (k : ℕ) :
    iteratedDeriv k (spatialIntegral (fun z => freezeTest s z * u z)) 0 =
      spatialIntegral (fun z => s z * D k u z) 0 := by
  rw [spatialIntegral_iterated ((frozen_test S).mul U).left]
  apply integral_slice
  intro x
  rw [← congrFun (scalar_iterated ((frozen_test S).mul U).left k x) 0]
  change iteratedDeriv k (fun t => s (0,x) * u (t,x)) 0 = _
  rw [iteratedDeriv_const_mul_field,scalar_iterated U.left]

theorem frozen_localize {u : Scalar} (U : Test u) (k : ℕ) :
    (∀ s, Test s → iteratedDeriv k (spatialIntegral (fun z => freezeTest s z * u z)) 0 = 0) ↔
      ∀ x : Spatial, D k u (0,x) = 0 := by
  constructor
  · intro E
    have V : Test (D k u) := test (smooth_D U.left k)
      (periodic_scalar_D U.left (U.periodic trivial) k)
    apply localize V (Linked.const 0) 0
    intro s S
    rw [← frozen_pair S U,E s S]
    exact (integral_zero_slice (fun _ => mul_zero _)).symm
  · intro E s S
    rw [frozen_pair S U]
    exact integral_zero_slice (fun x => by rw [E x,mul_zero])

def normalGap (κ e μ : ℝ) (f : Fields) (c : Coeff) (s : Scalar) (t : ℝ) :=
  spatialIntegral (fun z => s z * dt (H κ e μ f) z) t -
    (spatialIntegral (normalPair κ e f c s (lapse f)) t -
     spatialIntegral (shiftAction κ e μ f s) t)

def tangentGap (κ e μ : ℝ) (f : Fields) (i : Axis) (s : Scalar) (t : ℝ) :=
  spatialIntegral (fun z => s z * dt (M κ e f i) z) t -
    spatialIntegral (lieAction κ e μ f i s) t

theorem normal_local (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (c : Coeff) : Test (defectH κ e μ f) ∧ ∀ s, Test s →
      normalGap κ e μ f c s = spatialIntegral (fun z => s z * defectH κ e μ f z) := by
  have B := H_test κ e μ hf hp
  have N := lapse_test hf hp
  have U := beta_test hf hp
  have J := raised_test κ e hf hp
  have L (i) := (U i).mul B
  have R (i) := N.mul (J i)
  have Y : Test (normalB κ e f) := Linked.sum (fun i => (N.spatial i).mul (J i))
  have Z (i) : Test (normalF κ e μ f i) := (L i).add (R i)
  have K : localRate (normalB κ e f) (normalF κ e μ f) = normalRate κ e μ f := by
    funext z
    unfold normalF
    simp only [localRate,normalB,normalRate,fun i => sum_dx (L i).left (R i).left i z,
      sum_add_distrib]
    ring
  have A : Test (normalRate κ e μ f) := by
    rw [← K]
    exact Y.add (Linked.sum fun i => (Z i).spatial i)
  refine ⟨(testDt B).sub A,fun s S => ?_⟩
  funext t
  rw [normalGap,normal_action hk e μ hf hp c S,smear S Y Z t,K]
  simp only [defectH,mul_sub]
  rw [spatialIntegral_sub (S.mul (testDt B)).left.continuous (S.mul A).left.continuous]

theorem tangent_local (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (i : Axis) : Test (defectM κ e μ f i) ∧ ∀ s, Test s →
      tangentGap κ e μ f i s = spatialIntegral (fun z => s z * defectM κ e μ f i z) := by
  have B := H_test κ e μ hf hp
  have C := M_test κ e hf hp
  have N := lapse_test hf hp
  have U := beta_test hf hp
  have Y : Test (tangentB κ e μ f i) :=
    ((N.spatial i).mul B).add (Linked.sum (fun j => ((U j).spatial i).mul (C j)))
  have Z (j) : Test (tangentF κ e f i j) := (U j).mul (C i)
  have K : localRate (tangentB κ e μ f i) (tangentF κ e f i) = tangentRate κ e μ f i := by
    funext z
    unfold tangentF
    simp only [localRate,tangentB,tangentRate,sum_add_distrib]
    ring
  have A : Test (tangentRate κ e μ f i) := by
    rw [← K]
    exact Y.add (Linked.sum fun j => (Z j).spatial j)
  refine ⟨(testDt (C i)).sub A,fun s S => ?_⟩
  funext t
  rw [tangentGap,tangent_action,smear S Y Z t,K]
  simp only [defectM,mul_sub]
  rw [spatialIntegral_sub (S.mul (testDt (C i))).left.continuous (S.mul A).left.continuous]

/-- No driver appears in these four smeared tests. Only order k at
time zero is required at the induction step indexed by k. -/
def SmearedCoefficientTest (κ e μ : ℝ) (f : Fields) (c : Coeff) (start : ℕ) : Prop :=
  ∀ k ≥ start, GeometricFlat κ e μ f (k+1) → PrimaryFlat f (k+2) →
    ∀ s, Test s → iteratedDeriv k (normalGap κ e μ f c (freezeTest s)) 0 = 0 ∧
      ∀ i, iteratedDeriv k (tangentGap κ e μ f i (freezeTest s)) 0 = 0

theorem smeared_coefficient_iff (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (c : Coeff) : SmearedCoefficientTest κ e μ f c start ↔ CoefficientTest κ e μ f start := by
  obtain ⟨A,B⟩ := normal_local hk e μ hf hp c
  have C := tangent_local κ e μ hf hp
  constructor
  · intro test k h F P x
    constructor
    · refine (frozen_localize A k).mp ?_ x
      intro s S
      rw [← B _ (frozen_test S)]
      exact (test k h F P s S).1
    · intro i
      refine (frozen_localize (C i).1 k).mp ?_ x
      intro s S
      rw [← (C i).2 _ (frozen_test S)]
      exact (test k h F P s S).2 i
  · intro test k h F P s S
    constructor
    · rw [B _ (frozen_test S)]
      exact (frozen_localize A k).mpr (fun x => (test k h F P x).1) s S
    · intro i
      rw [(C i).2 _ (frozen_test S)]
      exact (frozen_localize (C i).1 k).mpr (fun x => (test k h F P x).2 i) s S

theorem smeared_coefficient_propagation (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0) (I : ∀ x, primaryZero f (0,x))
    (seed : GeometricFlat κ e μ f (start+1))
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) (c : Coeff) :
    SmearedCoefficientTest κ e μ f c start ↔ ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f :=
  (smeared_coefficient_iff hk hf hp c).trans (coefficient_propagation hk he ht hf hp law G I seed A)

theorem charged_smeared_coefficients (h : ChargedEndpoint b f T)
    (H0 : ∀ x : Spatial, dt (H 1 2 1 f) (0,x)=0)
    (M0 : ∀ (i : Axis) (x : Spatial), dt (M 1 2 f i) (0,x)=0)
    {c : Coeff} (test : SmearedCoefficientTest 1 2 1 f c 1) :
    GravityJets 1 2 1 f ∧ (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ∧
      ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
        ProjectedLimit 1 2 1 τ b f :=
  charged_coefficients h H0 M0 ((smeared_coefficient_iff one_ne_zero h.hf h.hp c).mp test)

#print axioms smeared_coefficient_propagation
#print axioms charged_smeared_coefficients

end EMKG.Full.Geometry.Charged.Jets.ADM
