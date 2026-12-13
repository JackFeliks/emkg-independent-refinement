import GeometricFields
import RicciSpatialEvolution
import GaussTime

/-! The canonical Gauss residual is the true Lorentz volume times
the temporal contravariant spacetime Maxwell residual. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff
set_option maxHeartbeats 1600000

theorem divergence_twoForm_density {Γ : Index → EndField} (ht : TorsionFree Γ)
    {V : Field} (hv : Differentiable ℝ V) (tr : VolumeTrace Γ V) {U : EndField}
    (hu : smoothEnd U) (skew : trans U = -U) (b : Index) (z : SpaceTime) :
    (∑ a, coordD a (fun w => V w * U w a b) z) = V z * ∑ a, upperD Γ a U z a b := by
  have swap : (∑ a, ∑ k, Γ k z k a * U z a b) = ∑ a, ∑ k, Γ a z a k * U z k b :=
    Finset.sum_comm
  have vanish : (∑ a, ∑ k, U z a k * Γ a z b k) = 0 := by
    have H : (∑ a, ∑ k, U z a k * Γ a z b k) = -(∑ k, ∑ a, U z k a * Γ k z b a) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      have s : U z a k = -U z k a := congrArg (fun F : EndField => F z k a) skew
      rw [s,ht a k z b,neg_mul]
    linarith
  have Vsum : (∑ a, (V z * ∑ k, Γ k z k a)*U z a b) =
      V z * (∑ a, ∑ k, Γ a z a k * U z k b) := by
    rw [← swap,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc,Finset.sum_mul]
  change (∑ a, coordD a (fun w => V w * U w a b) z) = V z *
    ∑ a, ((coordD a (fun w => U w a b) z + ∑ k, Γ a z a k * U z k b) +
      ∑ k, U z a k * Γ a z b k)
  have VT (i) := tr i z
  simp only [coordD_product hv ((hu _ _).differentiable (by simp)),VT,Finset.sum_add_distrib,
    Vsum,vanish,add_zero,← Finset.mul_sum]
  ring

private theorem raised_skew {Q : EndField} (sq : trans Q = Q) (A : OneForm) :
    trans (raiseFaraday Q (faraday A)) = -raiseFaraday Q (faraday A) := by
  simp only [raiseFaraday,trans_mul,sq,faraday_skew,mul_neg,neg_mul,mul_assoc]

theorem sliceVolume {N : ℝ → ℝ} {γ : SpaceTime → Mat} (hs : ∀ z, (γ z).IsSymm)
    (pos : ∀ t, 0 < N t) (z : SpaceTime) :
    lorentzVolume (sliceMetric N γ) z = N z.1 * vol (liftedConfig N γ z) := by
  simp only [lorentzVolume,vol,liftedConfig_metric hs,sliceMetric_det,neg_mul,neg_neg,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pos _).le]

theorem raisedFaraday_flux (κ : ℝ) {N : ℝ → ℝ} {γ : SpaceTime → Mat}
    (pos : ∀ t, 0 < N t) (hs : ∀ z, (γ z).IsSymm) (det : ∀ z, 0 < (γ z).det)
    (A : Axis → Field) (u v : Field) (z : SpaceTime) (i : Axis) :
    let g := sliceMetric N γ
    let Q := inverseMetric g
    lorentzVolume g z * raiseFaraday Q (faraday (temporalPotential A)) z (some i) none =
      (geometricFields κ N γ A u v).E i z := by
  dsimp only
  let F := faraday (temporalPotential A)
  have sw (a : Index) : F z a none = -F z none a :=
    congrArg (fun G : EndField => G z none a) (faraday_skew (temporalPotential A))
  have hi := slice_inverse_eq N γ z (pos _).ne' (det _).ne'
  change lorentzVolume (sliceMetric N γ) z * ((inverseMetric (sliceMetric N γ) z * F z *
    inverseMetric (sliceMetric N γ) z) (some i) none) = _
  rw [hi,sliceVolume hs pos]
  simp only [geometricFields,Matrix.mul_apply,Fintype.sum_option,sliceInverse,zero_mul,mul_zero,
    Finset.sum_const_zero,add_zero,zero_add]
  simp_rw [sw (some _),mul_neg,Finset.sum_neg_distrib]
  change _ = vol (liftedConfig N γ z) / N z.1 * ∑ j, (γ z)⁻¹ i j * F z none (some j)
  field_simp [(pos _).ne']

theorem density_scalarCurrent (κ e : ℝ) {N : ℝ → ℝ} {γ : SpaceTime → Mat}
    (pos : ∀ t, 0 < N t) (hs : ∀ z, (γ z).IsSymm) (det : ∀ z, 0 < (γ z).det)
    (A : Axis → Field) (u v : Field) (z : SpaceTime) :
    let g := sliceMetric N γ
    let Q := inverseMetric g
    let f := geometricFields κ N γ A u v
    lorentzVolume g z * scalarCurrent e Q (temporalPotential A) u v none z =
      -(e * Repair.Midpoint.charge (f.p z) (f.φ z)) := by
  dsimp only
  rw [sliceVolume hs pos]
  simp only [scalarCurrent,raiseOne,slice_inverse_eq N γ z (pos _).ne' (det _).ne',Fintype.sum_option,
    sliceInverse,zero_mul,Finset.sum_const_zero,add_zero,chargedGrad,temporalPotential,
    Pi.zero_apply,mul_zero,sub_zero,geometricFields,Repair.Midpoint.charge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp [(pos _).ne']
  ring

theorem geometric_gauss_identity (κ e : ℝ) {N : ℝ → ℝ} {γ : SpaceTime → Mat}
    (hn : ContDiff ℝ ∞ N) (pos : ∀ t, 0 < N t) (hg : smoothEndSpatial γ)
    (hs : ∀ z, (γ z).IsSymm) (det : ∀ z, 0 < (γ z).det) {A : Axis → Field} {u v : Field}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    let g := sliceMetric N γ
    let Q := inverseMetric g
    let f := geometricFields κ N γ A u v
    continuumGauss e f z = lorentzVolume g z * (maxwellSource (leviCivita g Q) Q
      (faraday (temporalPotential A)) none z - scalarCurrent e Q (temporalPotential A) u v none z) := by
  intro g Q f
  let F := faraday (temporalPotential A)
  let U := raiseFaraday Q F
  have chart := regularSliceChart_of_metric hn pos hg hs det 0
  have hU : smoothEnd U := (chart.smoothInverse.mul (smooth_faraday (temporalPotential_smooth hA))).mul chart.smoothInverse
  have sq : trans U = -U := raised_skew (symmetric_inverse chart.symmetric chart.inverse) _
  have E := divergence_twoForm_density (leviCivita_torsionFree chart.symmetric Q)
    (lorentzVolume_differentiable chart.smoothMetric chart.determinant)
    (canonical_volumeTrace chart.smoothMetric chart.symmetric chart.inverse chart.determinant)
    hU sq none z
  have zero : (fun w => lorentzVolume g w * U w none none) = 0 := by
    funext w
    have H : U w none none = -U w none none := congrArg (fun F : EndField => F w none none) sq
    rw [show U w none none = 0 by linarith,mul_zero]; rfl
  have flux (i : Axis) : (fun w => lorentzVolume g w * U w (some i) none) = f.E i :=
    funext fun w => raisedFaraday_flux κ pos hs det A u v w i
  have d (i : Axis) : coordD (some i) (f.E i) z = spatialD (f.E i) z i :=
    coordD_fderiv (some i) (((geometricFields_regular κ hn pos hg hs det hA hu hv).E i).differentiable (by simp)) z
  change (∑ a, coordD a (fun w => lorentzVolume g w * U w a none) z) =
    lorentzVolume g z * maxwellSource (leviCivita g Q) Q F none z at E
  rw [Fintype.sum_option,zero] at E
  have dz : coordD none (0 : Field) z = 0 := by simp [coordD]
  simp only [dz,zero_add] at E
  have dflux (i : Axis) : coordD (some i) (fun w => lorentzVolume g w * U w (some i) none) z = spatialD (f.E i) z i := by rw [flux i,d i]
  simp only [dflux] at E
  have J := density_scalarCurrent κ e pos hs det A u v z
  change lorentzVolume g z * scalarCurrent e Q (temporalPotential A) u v none z =
    -(e * Repair.Midpoint.charge (f.p z) (f.φ z)) at J
  change (∑ i, spatialD (f.E i) z i) + _ = lorentzVolume g z * (maxwellSource (leviCivita g Q) Q F none z - _)
  rw [E,mul_sub,J]; ring

#print axioms geometric_gauss_identity
end EMKG.Full.Geometry.Subsidiary
