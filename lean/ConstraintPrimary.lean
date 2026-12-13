import ConstraintPrimaryRate
import ConstraintTrace

/-! Initial gravitational constraint test on genuine Hamiltonian solutions.
A Euclidean initial configuration is required only on the initial slice.
The full time-dependent fields need not remain Euclidean. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f b : Fields} {κ e μ T : ℝ}

theorem primary_initial_rate (hk : κ ≠ 0) (ht : 0 ≤ T)
    (hf : RegularFields f) (hp : PeriodicFields f) (hb : RegularFields b)
    (hs : Primary.Slice b) (eq : SliceEq f b) (law : VariationalLaw κ e μ T f)
    (x : Spatial) :
    HasDerivAt (fun t => N (f.P (t,x))) (hamC κ e μ f (0,x) / κ) 0 ∧
    ∀ j, HasDerivAt (fun t => shift (f.P (t,x)) j) (2 * momC κ e f j (0,x) / κ) 0 := by
  obtain ⟨HC,MC,_⟩ := gravity_trace κ e μ hf hb eq x
  obtain ⟨A,B⟩ := Primary.flat_primary_rate hk e μ hb hs (0,x)
  have V : timeField f (0,x) = flow κ e μ b (0,x) :=
    ((variational_iff κ e μ f hf hp T).mp law 0 ⟨le_rfl,ht⟩ x).trans
      (euler_trace κ e μ hf hb eq x)
  have H (i : Fin 10) : HasDerivAt (fun t => f.P (t,x) i) ((flow κ e μ b (0,x)).1.2 i) 0 := by
    let L := (EuclideanSpace.proj i : Physical.V →L[ℝ] ℝ)
    rw [← V]
    exact L.hasFDerivAt.comp_hasDerivAt 0 (field_value_derivative hf x 0).fst.snd
  constructor
  · apply (H 6).congr_deriv
    rw [HC,← A,mul_div_cancel_left₀ _ hk]
    rfl
  · intro j
    apply (H ⟨j.val+7,by omega⟩).congr_deriv
    rw [MC,← B j]
    change shift (flow κ e μ b (0,x)).1.2 j = _
    field_simp

theorem primary_test (hk : κ ≠ 0) (ht : 0 ≤ T)
    (hf : RegularFields f) (hp : PeriodicFields f) (hb : RegularFields b)
    (hs : Primary.Slice b) (eq : SliceEq f b) (law : VariationalLaw κ e μ T f)
    (x : Spatial) :
    gravityZero κ e μ f (0,x) ↔
      HasDerivAt (fun t => N (f.P (t,x))) 0 0 ∧
      ∀ j, HasDerivAt (fun t => shift (f.P (t,x)) j) 0 0 := by
  obtain ⟨A,B⟩ := primary_initial_rate hk ht hf hp hb hs eq law x
  constructor
  · rintro ⟨H,M⟩
    exact ⟨A.congr_deriv (by rw [H,zero_div]),
      fun j => (B j).congr_deriv (by rw [M, mul_zero,zero_div])⟩
  · rintro ⟨n,s⟩
    refine ⟨?_,fun j => ?_⟩
    · simpa [div_eq_zero_iff,hk] using A.unique n
    · simpa [div_eq_zero_iff,hk] using (B j).unique (s j)

theorem electric_slice (d : SpatialData) (κ e μ : ℝ) : Primary.Slice (d.fields κ e μ) := by
  refine ⟨d.metric_value κ e μ,?_,?_,?_,?_⟩
  · intro z
    simp [SpatialData.fields]
  · intro z
    exact Gowdy.shift_config _ _
  · intro z
    funext j
    simp [spatialD,SpatialData.fields]
  · intro z
    simp [primaryZero,SpatialData.fields,initialMomentum]

theorem magnetic_slice_flat (d : MagneticData) (κ e μ : ℝ) : Primary.Slice (d.fields κ e μ) := by
  have E := electric_slice d.toSpatialData κ e μ
  refine ⟨E.flat,E.lapse,E.shiftX,E.grad,?_⟩
  intro z
  simp [primaryZero,MagneticData.fields,initialMomentum]

theorem electric_primary (d : SpatialData) (hk : κ ≠ 0) (ht : 0 ≤ T)
    (hf : RegularFields f) (hp : PeriodicFields f) (eq : SliceEq f (d.fields κ e μ))
    (law : VariationalLaw κ e μ T f) (x : Spatial) :
    HasDerivAt (fun t => N (f.P (t,x))) 0 0 ∧
    ∀ j, HasDerivAt (fun t => shift (f.P (t,x)) j) 0 0 := by
  have H := gravity_initial_of_data (e:=e) (μ:=μ) hk hf (d.regular κ e μ) eq (d.secondForm κ e μ)
    (fun _ => Matrix.diagonal_transpose _) (fun _ => rfl) x (d.scalar_constraint κ e μ _)
    (fun j => by rw [d.momentum_constraint,d.matter_momentum,mul_zero])
  exact (primary_test hk ht hf hp (d.regular κ e μ) (electric_slice d κ e μ) eq law x).mp H.1

theorem magnetic_primary (d : MagneticData) (hk : κ ≠ 0) (he : e≠0) (ht : 0 ≤ T)
    (hf : RegularFields f) (hp : PeriodicFields f) (eq : SliceEq f (d.fields κ e μ))
    (law : VariationalLaw κ e μ T f) (x : Spatial) :
    HasDerivAt (fun t => N (f.P (t,x))) 0 0 ∧
    ∀ j, HasDerivAt (fun t => shift (f.P (t,x)) j) 0 0 :=
  (primary_test hk ht hf hp (d.regular κ e μ) (magnetic_slice_flat d κ e μ) eq law x).mp
    (magnetic_gravity_initial d hk he hf eq x).1

#print axioms primary_initial_rate
#print axioms primary_test
#print axioms electric_primary
#print axioms magnetic_primary
end EMKG.Full.Geometry.Charged.Jets

