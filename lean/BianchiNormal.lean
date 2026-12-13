import BianchiResidual

/-! Initial Hamiltonian and momentum normal projections of a spacetime
Einstein residual in a zero-shift chart. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
open Set

def covariantResidual (g Q : EndField) (M : Tensor) (a b : Index) (z : SpaceTime) : ℝ :=
  ∑ k, g z a k * (einsteinOf g Q k b z - M k b z)

/-- The unit future normal is ∂t/N. These are the energy and momentum
projections of the covariant Einstein residual against this normal. -/
def geometricConstraints (N : ℝ → ℝ) (g Q : EndField) (M : Tensor) (t : ℝ) : Prop :=
  ∀ x : Spatial, covariantResidual g Q M none none (t,x)/(N t)^2 = 0 ∧
    ∀ i : Axis, covariantResidual g Q M none (some i) (t,x)/(N t) = 0

theorem covariant_time_row {N q g Q τ} (h : RegularSliceChart N q g Q τ)
    (M : Tensor) (b : Index) (t : ℝ) (x : Spatial) :
    covariantResidual g Q M none b (t,x) =
      -(N t)^2 * (einsteinOf g Q none b (t,x)-M none b (t,x)) := by
  have E (a : Index) : g (t,x) none a = metric N q none a (t,x) :=
    congrArg (fun T : Tensor => T none a (t,x)) h.chart
  simp only [covariantResidual,E,Fintype.sum_option,metric,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,add_zero]

theorem geometricConstraints_iff {N q g Q τ} (h : RegularSliceChart N q g Q τ)
    (M : Tensor) (t : ℝ) (pos : 0 < N t) :
    geometricConstraints N g Q M t ↔ normalZero (residualDensity g Q M) t := by
  have hk (x : Spatial) (b : Index) :
      covariantResidual g Q M none b (t,x) = 0 ↔
      einsteinOf g Q none b (t,x)-M none b (t,x)=0 := by
    rw [covariant_time_row h,mul_eq_zero]
    simp [pos.ne']
  have proj : geometricConstraints N g Q M t ↔
      ∀ x b, einsteinOf g Q none b (t,x)-M none b (t,x)=0 := by
    constructor
    · intro H x b
      cases b with
      | none => exact (hk _ _).mp ((div_eq_zero_iff.mp (H x).1).resolve_right (pow_ne_zero 2 pos.ne'))
      | some i => exact (hk _ _).mp ((div_eq_zero_iff.mp ((H x).2 i)).resolve_right pos.ne')
    · intro H x
      exact ⟨by rw [(hk _ _).mpr (H x none),zero_div],
        fun i => by rw [(hk _ _).mpr (H x (some i)),zero_div]⟩
  rw [proj]
  constructor
  · intro H x b
    change lorentzVolume g (t,x) * ∑ k, (einsteinOf g Q none k (t,x) - M none k (t,x)) * Q (t,x) k b = 0
    simp [H]
  · intro H x b
    have e := congrFun (mixed_raisedDensity h.inverse (lorentzVolume g) (einsteinOf g Q-M) none b) (t,x)
    change (∑ k, residualDensity g Q M none k (t,x)*g (t,x) k b) =
      lorentzVolume g (t,x) * (einsteinOf g Q none b (t,x)-M none b (t,x)) at e
    simp only [H x,zero_mul,Finset.sum_const_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (Real.sqrt_pos.mpr (neg_pos.mpr (h.determinant (t,x)))).ne'

/-- The spatial block of the densitized residual vanishes when its
ordinary covariant spatial block vanishes, in the same zero-shift chart. -/
theorem density_spatial_of_covariant {N q g Q τ} (h : RegularSliceChart N q g Q τ)
    (M : Tensor) (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Spatial)
    (sp : ∀ i j, covariantResidual g Q M (some i) (some j) (t,x) = 0)
    (i j : Axis) : residualDensity g Q M (some i) (some j) (t,x) = 0 := by
  let z := (t,x)
  have he (a b : Index) : g z a b = metric N q a b z :=
    congrArg (fun T : Tensor => T a b z) h.chart
  have inv : g z*Q z = 1 := congrFun h.inverse z
  have vanish : Q z none (some j) = 0 := by
    have e := congrArg (fun L : Matrix Index Index ℝ => L none (some j)) inv
    simp only [Matrix.mul_apply,Matrix.one_apply,Fintype.sum_option,he,metric,Pi.zero_apply,
      zero_mul,Finset.sum_const_zero,add_zero] at e
    simpa [z,(h.positive t ht).ne'] using e
  have eq (k : Axis) : einsteinOf g Q (some i) (some k) z - M (some i) (some k) z = 0 := by
    let w := fun l => einsteinOf g Q (some l) (some k) z - M (some l) (some k) z
    have e : q z *ᵥ w = 0 := by
      funext a
      have sk := sp a k
      change ∑ l, g z (some a) l * (einsteinOf g Q l (some k) z-M l (some k) z) = 0 at sk
      change (∑ l, q z a l * (einsteinOf g Q (some l) (some k) z - M (some l) (some k) z)) = 0
      simpa only [Fintype.sum_option,he,metric,Pi.zero_apply,zero_mul,zero_add] using sk
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (M := q z) (h.nondegenerate t ht x) e) i
  change lorentzVolume g z * (∑ k, (einsteinOf g Q (some i) k z - M (some i) k z) * Q z k (some j)) = 0
  simp only [Fintype.sum_option,vanish,eq,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]

#print axioms density_spatial_of_covariant
#print axioms geometricConstraints_iff
end EMKG.Full.Geometry.Subsidiary
