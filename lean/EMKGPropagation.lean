import BianchiResidual
import ChargedStress
import BianchiSlice
import BianchiNormal

/-! The geometric constraint theorem specialized to explicit field
stresses and matter evolution in four spacetime coordinates. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
open Set
set_option maxHeartbeats 1700000

private theorem maxwell_decompose (Q F : EndField) :
    emStress Q F = traceTensor (fun z => ((raiseFaraday Q F * F) z).trace*(1/4)) -
      tensorOf (raiseFaraday Q F * F) := by
  funext a b z
  let M := (raiseFaraday Q F * F) z
  change ((M.trace*(1/4)) • (1 : Matrix Index Index ℝ)) a b - M a b =
    traceTensor _ a b z - M a b
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : a=b <;> simp [h,traceTensor,M]

theorem maxwell_stress_symmetric {Q : EndField} (hq : trans Q = Q) (A : Index → Field) :
    UpperSym Q (emStress Q (faraday A)) := by
  rw [maxwell_decompose]
  apply upperSym_sub (upperSym_trace hq _)
  change trans ((raiseFaraday Q (faraday A) * faraday A)*Q) = (raiseFaraday Q (faraday A)*faraday A)*Q
  simp only [raiseFaraday,trans_mul,hq,faraday_skew]
  noncomm_ring

theorem maxwell_stress_smooth {Q : EndField} (hq : smoothEnd Q) {A : Index → Field}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (a b : Index) : ContDiff ℝ ∞ (emStress Q (faraday A) a b) := by
  let F := faraday A
  let M := raiseFaraday Q F * F
  have hf := smooth_faraday hA
  have hm : smoothEnd M := ((hq.mul hf).mul hq).mul hf
  have ht : ContDiff ℝ ∞ (fun w => (M w).trace) := ContDiff.sum (fun k _ => hm k k)
  rw [maxwell_decompose]
  exact (smoothTraceTensor (ht.mul contDiff_const) a b).sub (hm a b)

/-- Vacuum Maxwell matter. On the common slab, all mixed Einstein
equations follow from Maxwell, the spatial Einstein equations and the
initial normal constraints. -/
theorem einstein_maxwell_propagation {N q g Q τ} (h : RegularSliceChart N q g Q τ)
    {A : Index → Field} (hA : ∀ i, ContDiff ℝ ∞ (A i)) (κ : ℝ)
    (maxwell : ∀ t ∈ Icc 0 τ, ∀ x b, maxwellSource (leviCivita g Q) Q (faraday A) b (t,x) = 0)
    (spatial : ∀ t ∈ Icc 0 τ, ∀ x i j, residualDensity g Q (coupleStress (κ/2) (emStress Q (faraday A)))
      (some i) (some j) (t,x) = 0)
    (initial : normalZero (residualDensity g Q (coupleStress (κ/2) (emStress Q (faraday A)))) 0) :
    ∀ t ∈ Icc 0 τ, normalZero (residualDensity g Q (coupleStress (κ/2) (emStress Q (faraday A)))) t ∧
      ∀ x a b, einsteinOf g Q a b (t,x) = κ/2*emStress Q (faraday A) a b (t,x) := by
  have hs := symmetric_inverse h.symmetric h.inverse
  have hu := maxwell_stress_symmetric hs A
  have m (t) (ht : t ∈ Icc 0 τ) (x j) :
      divMixed (leviCivita g Q) (emStress Q (faraday A)) j (t,x) = 0 := by
    have d := maxwell_stress_divergence _ (leviCivita_torsionFree h.symmetric Q)
      h.smoothInverse (leviCivita_inverse_parallel h.smoothMetric h.smoothInverse h.symmetric h.inverse)
      hs hA (fun _ _ => 0) j (t,x) (maxwell t ht x)
    simpa only [divMixed,mul_zero,Finset.sum_const_zero] using d
  have n := stress_normal_propagation h
    (fun a b => (maxwell_stress_smooth h.smoothInverse hA a b).differentiable (by simp))
    hu (κ/2) m spatial initial
  exact fun t ht => ⟨n t ht,fullEinstein_of_normal h hu (κ/2) t (spatial t ht) (n t ht)⟩

private theorem oneStress_decompose (Q : EndField) (w : OneForm) :
    oneStress Q w = tensorOf (dyad Q w) - traceTensor (fun z => (dyad Q w z).trace*(1/2)) := by
  funext a b z
  let M := dyad Q w z
  change M a b - ((M.trace*(1/2)) • (1 : Matrix Index Index ℝ)) a b =
    M a b - traceTensor _ a b z
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : a=b <;> simp [h,traceTensor,M]

theorem oneStress_upperSym {Q : EndField} (hq : trans Q = Q) (w : OneForm) :
    UpperSym Q (oneStress Q w) := by
  rw [oneStress_decompose]
  apply upperSym_sub _ (upperSym_trace hq _)
  change trans (dyad Q w * Q) = dyad Q w * Q
  simp only [dyad,trans_mul,trans_trans,hq]
  noncomm_ring

theorem totalStress_upperSym {Q : EndField} (hq : trans Q = Q) (e μ : ℝ)
    (A : OneForm) (u v : Field) : UpperSym Q (totalStress e μ Q A u v) :=
  upperSym_add (maxwell_stress_symmetric hq A)
    (upperSym_sub (upperSym_add (oneStress_upperSym hq _) (oneStress_upperSym hq _))
      (upperSym_trace hq _))

/-- The spatial Einstein equations and initial normal constraints imply all
Einstein equations for a smooth metric and charged massive scalar and
electromagnetic fields solving their evolution equations on the slab. -/
theorem emkg_propagation {N q g Q τ} (h : RegularSliceChart N q g Q τ)
    {A : OneForm} {u v : Field} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (κ e μ : ℝ)
    (kg : ∀ t ∈ Icc 0 τ, ∀ x, ChargedKGAt e μ (leviCivita g Q) Q A u v (t,x))
    (maxwell : ∀ t ∈ Icc 0 τ, ∀ x b, maxwellSource (leviCivita g Q) Q (faraday A) b (t,x) =
      scalarCurrent e Q A u v b (t,x))
    (spatial : ∀ t ∈ Icc 0 τ, ∀ x i j, residualDensity g Q (coupleStress (κ/2) (totalStress e μ Q A u v))
      (some i) (some j) (t,x) = 0)
    (initial : normalZero (residualDensity g Q (coupleStress (κ/2) (totalStress e μ Q A u v))) 0) :
    ∀ t ∈ Icc 0 τ, normalZero (residualDensity g Q (coupleStress (κ/2) (totalStress e μ Q A u v))) t ∧
      ∀ x a b, einsteinOf g Q a b (t,x) = κ/2*totalStress e μ Q A u v a b (t,x) := by
  have hs := symmetric_inverse h.symmetric h.inverse
  have hupp := totalStress_upperSym hs e μ A u v
  have conservation (t) (ht : t ∈ Icc 0 τ) (x j) := total_stress_conserved e μ
    (leviCivita g Q) (leviCivita_torsionFree h.symmetric Q) h.smoothInverse
    (leviCivita_inverse_parallel h.smoothMetric h.smoothInverse h.symmetric h.inverse) hs
    hA hu hv j (t,x) (kg t ht x) (maxwell t ht x)
  have n := stress_normal_propagation h
    (fun a b => (smooth_totalStress e μ h.smoothInverse hA hu hv a b).differentiable (by simp))
    hupp (κ/2) conservation spatial initial
  exact fun t ht => ⟨n t ht,fullEinstein_of_normal h hupp (κ/2) t (spatial t ht) (n t ht)⟩

/-- Coordinate-metric version with the unit-normal geometric constraints
and the ordinary covariant spatial Einstein equations as inputs. -/
theorem emkg_geometric_propagation {N : ℝ → ℝ} {q : SpaceTime → Matrix Axis Axis ℝ}
    (hn : ContDiff ℝ ∞ N) (pos : ∀ t, 0 < N t) (hq : smoothEndSpatial q)
    (hs : ∀ z, (q z).IsSymm) (det : ∀ z, 0 < (q z).det)
    {A : OneForm} {u v : Field} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (κ e μ τ : ℝ) :
    let g := sliceMetric N q
    let Q := inverseMetric g
    let Γ := leviCivita g Q
    let M := coupleStress (κ/2) (totalStress e μ Q A u v)
    (∀ t ∈ Icc 0 τ, ∀ x, ChargedKGAt e μ Γ Q A u v (t,x)) →
    (∀ t ∈ Icc 0 τ, ∀ x b, maxwellSource Γ Q (faraday A) b (t,x) = scalarCurrent e Q A u v b (t,x)) →
    (∀ t ∈ Icc 0 τ, ∀ x (i j : Axis), covariantResidual g Q M (some i) (some j) (t,x) = 0) →
    geometricConstraints N g Q M 0 →
    ∀ t ∈ Icc 0 τ, geometricConstraints N g Q M t ∧
      ∀ x a b, einsteinOf g Q a b (t,x) = M a b (t,x) := by
  intro g Q Γ M kg maxwell spatial initial
  have h := regularSliceChart_of_metric hn pos hq hs det τ
  have E := emkg_propagation h hA hu hv κ e μ kg maxwell (fun t ht x =>
    density_spatial_of_covariant h M t ht x (spatial t ht x))
    ((geometricConstraints_iff h M 0 (pos 0)).mp initial)
  exact fun t ht => ⟨(geometricConstraints_iff h M t (pos t)).mpr (E t ht).1,(E t ht).2⟩

#print axioms emkg_geometric_propagation
#print axioms einstein_maxwell_propagation
#print axioms emkg_propagation
end EMKG.Full.Geometry.Subsidiary
