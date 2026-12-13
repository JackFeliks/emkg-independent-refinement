import ConstraintClosure

/-! Initial coefficient criterion for propagation. Only the first unresolved
coefficient is tested after all earlier constraints have vanished. There is
no hypothesis on the constraint values at positive time. -/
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

def defectH (κ e μ : ℝ) (f : Fields) : Scalar :=
  fun z => dt (H κ e μ f) z - normalRate κ e μ f z

def defectM (κ e μ : ℝ) (f : Fields) (i : Axis) : Scalar :=
  fun z => dt (M κ e f i) z - tangentRate κ e μ f i z

def CoefficientTest (κ e μ : ℝ) (f : Fields) (start : ℕ) : Prop :=
  ∀ k ≥ start, GeometricFlat κ e μ f (k+1) → PrimaryFlat f (k+2) →
    ∀ x : Spatial, D k (defectH κ e μ f) (0,x) = 0 ∧
      ∀ i, D k (defectM κ e μ f i) (0,x) = 0

/-- Subtracting a term with enough vanishing derivatives has no effect on
the coefficient under test. -/
theorem remove_flat {u r : Scalar} (hu : ContDiff ℝ ∞ u) (R : Z (k+1) r) (x : Spatial) :
    D k (fun z => u z - r z) (0,x) = D k u (0,x) := by
  have U : Linked (k+1) False u u := ⟨hu,hu,fun _ _ _ => rfl,False.elim⟩
  have E := (U.sub R).agrees
  simp only [Pi.zero_apply,sub_zero] at E
  exact E k (Nat.lt_succ_self k) x

theorem Driver.inert {u r : Scalar} (R : Driver f r) (hf : RegularFields f)
    (hu : ContDiff ℝ ∞ u) (P : PrimaryFlat f (k+2)) (x : Spatial) :
    D k (fun z => u z - r z) (0,x) = D k u (0,x) :=
  remove_flat hu (R.zero_of (asZ (πN_smooth hf) (fun j hj => P.1 j (by omega)))
    (fun i => asZ (πB_smooth hf i) (fun j hj => P.2 i j (by omega)))) x

theorem lower_vanish (hf : RegularFields f) (F : GeometricFlat κ e μ f (k+1))
    (P : PrimaryFlat f (k+2)) : Vanish κ e μ f (k+1) :=
  ⟨Z.mul ((volume_smooth hf).neg.div_const κ) (asZ (hamC_smooth κ e μ hf) F.1),
   fun i => Z.mul (((contDiff_const (c:=(-2:ℝ))).mul (volume_smooth hf)).div_const κ)
     (asZ (momC_smooth κ e i hf) (F.2 i)),
   asZ (πN_smooth hf) (fun j hj => P.1 j (by omega)),
   fun i => asZ (πB_smooth hf i) (fun j hj => P.2 i j (by omega))⟩

theorem defect_leading (hf : RegularFields f) (F : GeometricFlat κ e μ f (k+1))
    (P : PrimaryFlat f (k+2)) (x : Spatial) :
    D k (defectH κ e μ f) (0,x) = D (k+1) (H κ e μ f) (0,x) ∧
    ∀ i, D k (defectM κ e μ f i) (0,x) = D (k+1) (M κ e f i) (0,x) := by
  have V := lower_vanish hf F P
  exact ⟨remove_flat (smooth_dt (H_smooth κ e μ hf)) (V.normal_rate hf) x,
    fun i => remove_flat (smooth_dt (M_smooth κ e hf i)) (V.tangent_rate hf i) x⟩

private theorem extend_flat {u : Scalar} (F : Flat (k+1) u)
    (E : ∀ x, D (k+1) u (0,x) = 0) : Flat (k+2) u := by
  intro i hi x
  by_cases h : i=k+1
  · subst i; exact E x
  · exact F i (by omega) x

theorem coefficient_step (hk : κ ≠ 0) (hf : RegularFields f)
    (F : GeometricFlat κ e μ f (k+1)) (P : PrimaryFlat f (k+2)) :
    (∀ x : Spatial, D k (defectH κ e μ f) (0,x) = 0 ∧
      ∀ i, D k (defectM κ e μ f i) (0,x) = 0) ↔ GeometricFlat κ e μ f (k+2) := by
  have E := defect_leading hf F P
  have O := volume_smooth hf
  have V (z) : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have A := O.neg.div_const κ
  have B := ((contDiff_const (c:=(-2:ℝ))).mul O).div_const κ
  constructor
  · intro test
    have R := lower_vanish hf F P
    have L := extend_flat R.normal.flat (fun x => (E x).1.symm.trans (test x).1)
    have J (i) := extend_flat (R.tangential i).flat
      (fun x => ((E x).2 i).symm.trans ((test x).2 i))
    exact ⟨extend_flat F.1 (Planar.unweight (H_smooth κ e μ hf) A
      (fun z => div_ne_zero (neg_ne_zero.mpr (V z)) hk) (fun _ => rfl) (k+1) L),
      fun i => extend_flat (F.2 i) (Planar.unweight (M_smooth κ e hf i) B
        (fun z => div_ne_zero (mul_ne_zero (by norm_num) (V z)) hk) (fun _ => rfl) (k+1) (J i))⟩
  · intro R x
    exact ⟨(E x).1.trans ((Z.mul A (asZ (hamC_smooth κ e μ hf) R.1)).flat _ (by omega) x),
      fun i => ((E x).2 i).trans
        ((Z.mul B (asZ (momC_smooth κ e i hf) (R.2 i))).flat _ (by omega) x)⟩

/-- The order-by-order test can begin after any finite number of verified
rates. No analyticity is required to settle every initial jet. -/
theorem coefficient_iff (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0) (I : ∀ x, primaryZero f (0,x))
    (seed : GeometricFlat κ e μ f (start+1)) :
    CoefficientTest κ e μ f start ↔ GravityJets κ e μ f ∧ ∀ n, PrimaryFlat f n := by
  constructor
  · intro test
    have low (j : ℕ) (hj : j ≤ start) : GeometricFlat κ e μ f (j+1) :=
      ⟨fun i hi => seed.1 i (by omega),fun a i hi => seed.2 a i (by omega)⟩
    have F (j : ℕ) : GeometricFlat κ e μ f (j+1) := by
      induction j with
      | zero => exact low 0 (Nat.zero_le _)
      | succ j ih =>
        by_cases c : start ≤ j
        · have P := (finite_primary hk he ht hf hp law G (j+1)).mpr ⟨I,ih⟩
          exact (coefficient_step hk hf ih P).mp (test j c ih P)
        · exact low (j+1) (by omega)
    refine ⟨fun k x => ⟨(F k).1 k (by omega) x,fun i => (F k).2 i k (by omega) x⟩,?_⟩
    intro n
    have P := (finite_primary hk he ht hf hp law G (n+1)).mpr ⟨I,F n⟩
    exact ⟨fun j hj => P.1 j (by omega),fun i j hj => P.2 i j (by omega)⟩
  · rintro ⟨J,_⟩ k _ F P
    exact (coefficient_step hk hf F P).mpr
      ⟨fun j _ x => (J j x).1,fun i j _ x => (J j x).2 i⟩

theorem coefficient_jets (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x))
    (test : CoefficientTest κ e μ f 0) :
    GravityJets κ e μ f ∧ ∀ n, PrimaryFlat f n := by
  apply (coefficient_iff hk he ht hf hp law G (fun x => (init x).2) _).mp test
  constructor
  · intro k hk x
    rw [show k = 0 by omega]
    exact (init x).1.1
  · intro i k hk x
    rw [show k = 0 by omega]
    exact (init x).1.2 i

theorem coefficient_propagation (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0) (I : ∀ x, primaryZero f (0,x))
    (seed : GeometricFlat κ e μ f (start+1))
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) :
    CoefficientTest κ e μ f start ↔ ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f := by
  rw [coefficient_iff hk he ht hf hp law G I seed,← primary_iff hk he ht hf hp law G A]
  exact ⟨And.right,fun p => ⟨primary_gravity_jets hk he ht hf hp law G p,p⟩⟩

theorem include_first_rates (hf : RegularFields f)
    (H0 : ∀ x : Spatial, dt (H κ e μ f) (0,x)=0)
    (M0 : ∀ (i : Axis) (x : Spatial), dt (M κ e f i) (0,x)=0)
    (test : CoefficientTest κ e μ f 1) : CoefficientTest κ e μ f 0 := by
  intro k _ F P x
  cases k with
  | zero =>
    have E := defect_leading hf F P x
    exact ⟨E.1.trans (H0 x),fun i => (E.2 i).trans (M0 i x)⟩
  | succ k => exact test (k+1) (by omega) F P x

theorem charged_coefficients (h : ChargedEndpoint b f T)
    (H0 : ∀ x : Spatial, dt (H 1 2 1 f) (0,x)=0)
    (M0 : ∀ (i : Axis) (x : Spatial), dt (M 1 2 f i) (0,x)=0)
    (test : CoefficientTest 1 2 1 f 1) :
    GravityJets 1 2 1 f ∧ (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ∧
      ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
        ProjectedLimit 1 2 1 τ b f := by
  have J := coefficient_jets one_ne_zero (by norm_num) h.ht h.hf h.hp h.law h.G h.init
    (include_first_rates h.hf H0 M0 test)
  have E := (even_iff h.hf h.hp).mpr J.2
  exact ⟨J.1,E,h.exact_test.mp E⟩

#print axioms coefficient_iff
#print axioms coefficient_propagation
#print axioms charged_coefficients

end EMKG.Full.Geometry.Charged.Jets.ADM
