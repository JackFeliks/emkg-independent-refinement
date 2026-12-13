import ConstraintEven
import ConstraintPrimaryIff

/-! Exact finite detector. The index k counts the number of gravitational
coefficients including order zero. The test only uses even time derivatives
of one spatial integral, up to and including order 2k. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}


def GeometricFlat (κ e μ : ℝ) (f : Fields) (n : ℕ) : Prop :=
  Flat n (hamC κ e μ f) ∧ ∀ i, Flat n (momC κ e f i)

theorem asZ {u : Scalar} {n : ℕ} (hu : ContDiff ℝ ∞ u) (h : Flat n u) : Z n u := by
  refine ⟨hu,contDiff_const,?_,False.elim⟩
  intro k hk x
  rw [scalar_zero_D]
  exact h k hk x

theorem finite_primary (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0) (n : ℕ) :
    PrimaryFlat f (n+1) ↔ (∀ x, primaryZero f (0,x)) ∧ GeometricFlat κ e μ f n := by
  constructor
  · intro P
    have H (k) (a : k < n) := primary_gravity_order hk he ht hf hp law G k
      ⟨fun i hi => P.1 i (by omega),fun j i hi => P.2 j i (by omega)⟩
    exact ⟨fun x => ⟨P.1 0 (by omega) x,fun j => P.2 j 0 (by omega) x⟩,
      fun k a x => (H k a x).1,fun j k a x => (H k a x).2 j⟩
  · rintro ⟨I,Q⟩
    have E : ∀ t ∈ Ioo 0 T, Instant κ e μ f t :=
      fun t h => instant_of_law he hf hp law G t (Ioo_subset_Icc_self h)
    induction n with
    | zero =>
      have A : ∀ i : ℕ, i < 1 → i = 0 := by omega
      exact ⟨fun i hi x => by rw [A i hi]; exact (I x).1,
        fun j i hi x => by rw [A i hi]; exact (I x).2 j⟩
    | succ k ih =>
      have P := ih ⟨fun i hi => Q.1 i (by omega),fun j i hi => Q.2 j i (by omega)⟩
      have A : Vanish κ e μ f (k+1) :=
        ⟨Z.mul ((volume_smooth hf).neg.div_const κ) (asZ (hamC_smooth κ e μ hf) Q.1),
          fun j => Z.mul (((contDiff_const (c:=(-2:ℝ))).mul (volume_smooth hf)).div_const κ)
            (asZ (momC_smooth κ e j hf) (Q.2 j)),
          asZ (πN_smooth hf) P.1,fun j => asZ (πB_smooth hf j) (P.2 j)⟩
      exact ⟨(A.advance ht (πN_smooth hf) (lapse_mod_driver hk hf) E
        (fun x => (I x).1) (Z.mul contDiff_const A.normal)).flat,
        fun j => (A.advance ht (πB_smooth hf j) (shift_mod_driver hk hf j) E
          (fun x => (I x).2 j) (Z.mul contDiff_const (A.tangential j))).flat⟩

theorem finite_test (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0) (k : ℕ) :
    (∀ n ≤ k, iteratedDeriv (2*n) (monitor f) 0 = 0) ↔
      (∀ x, primaryZero f (0,x)) ∧ GeometricFlat κ e μ f k := by
  rw [← finite_primary hk he ht hf hp law G k]
  constructor
  · intro E
    have S (n : ℕ) (hn : n ≤ k+1) : PrimaryFlat f n := by
      induction n with
      | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ n ih =>
        exact (monitor_step hf hp n (ih (by omega))).mp (E n (by omega))
    exact S (k+1) le_rfl
  · intro P n hn
    have S (m : ℕ) (hm : m ≤ k+1) : PrimaryFlat f m :=
      ⟨fun i hi => P.1 i (by omega),fun j i hi => P.2 j i (by omega)⟩
    exact (monitor_step hf hp n (S n (by omega))).mpr (S (n+1) (by omega))

theorem monitor_iff (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) :
    (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ↔ ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f :=
  (even_iff hf hp).trans (primary_iff hk he ht hf hp law G A)

#print axioms finite_test
#print axioms monitor_iff

end ADM

end EMKG.Full.Geometry.Charged.Jets
