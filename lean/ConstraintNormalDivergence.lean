import ConstraintShiftGeometry

/-! Spatial part of the antisymmetrized normal bracket, with the
vacuum momentum term and the full local divergence kept separately. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {s t : Scalar}

def normalCovector (s t : Scalar) (j : Axis) (z : SpaceTime) :=
  s z * spatialD t z j - t z * spatialD s z j

def spatialHess (f : Fields) (s : Scalar) (i j : Axis) (z : SpaceTime) :=
  spatialD (fun p => spatialD s p j) z i -
    ∑ k, spatialLeviCivita f.X k i j z * spatialD s z k

private theorem metric_cd {X : SpaceTime → V} (h : ContDiff ℝ ∞ X) (i j : Axis) :
    ContDiff ℝ ∞ (fun z => q (X z) i j) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_q h.contDiffAt i j

private theorem dxsum (F : Axis → Scalar) (h : ∀ i, ContDiff ℝ ∞ (F i)) (z : SpaceTime)
    (a : Axis) : spatialD (fun p => ∑ i, F i p) z a = ∑ i, spatialD (F i) z a :=
  (Gowdy.line_derivative (ContDiff.sum (s:=univ) fun i _ => h i) z (direction a)).unique
    (HasDerivAt.fun_sum (u:=univ) fun i _ => Gowdy.line_derivative (h i) z (direction a))

private theorem piMixed_D (hf : RegularFields f) (z : SpaceTime) (a j : Axis) :
    spatialD (fun y => (q (f.P y)*q (f.X y)) a j) z a =
      ∑ b, (q (spatialD f.P z a) a b * q (f.X z) b j +
        q (f.P z) a b * q (spatialD f.X z a) b j) := by
  simp only [Matrix.mul_apply]
  rw [dxsum _ (fun b => (metric_cd hf.P a b).mul (metric_cd hf.X b j))]
  exact sum_congr rfl fun b _ => by
    rw [spatialD_mul (metric_cd hf.P a b) (metric_cd hf.X b j),
      metric_spatial f.P hf.P,metric_spatial f.X hf.X]

private theorem lower_momentum (hk : κ ≠ 0) (hf : RegularFields f)
    (z : SpaceTime) (j : Axis) :
    vol (f.X z) / κ * GaugeExample.vacuumMomentum f.X (admK κ f) j z =
      ∑ a, ∑ b, (q (spatialD f.P z a) a b * q (f.X z) b j +
        q (f.P z) a b * ((q (spatialD f.X z a) b j +
          q (spatialD f.X z b) a j - q (spatialD f.X z j) a b)/2)) := by
  have E := vacuum_momentum_divergence κ hf j z
  simp only [piMixed_D hf,sum_add_distrib] at E
  have S : (∑ a, ∑ b, q (f.P z) a b * q (spatialD f.X z b) a j) =
      ∑ a, ∑ b, q (f.P z) a b * q (spatialD f.X z a) b j := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [show q (f.P z) b a = q (f.P z) a b from congrFun (congrFun (q_symmetric _) a) b]
  simp only [← mul_div_assoc,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,← sum_div,S]
  field_simp
  linarith only [E]

theorem raised_vacuum_momentum (hk : κ ≠ 0) (hf : RegularFields f)
    (z : SpaceTime) (i : Axis) :
    vol (f.X z) / κ * (∑ j, inv (f.X z) i j * GaugeExample.vacuumMomentum f.X (admK κ f) j z) =
      (∑ a, q (spatialD f.P z a) a i) +
        ∑ a, ∑ b, q (f.P z) a b * spatialLeviCivita f.X i a b z := by
  have M (j : Axis) := lower_momentum hk hf z j
  rw [mul_sum]
  simp only [mul_left_comm (vol (f.X z) / κ) (inv (f.X z) i _),M,mul_sum]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have C (b : Axis) : (∑ j, inv (f.X z) i j * q (f.X z) b j) = if i=b then 1 else 0 := by
    have H (j : Axis) : q (f.X z) b j = q (f.X z) j b :=
      congrFun (congrFun (q_symmetric _) j) b
    simp only [H,inv,← Matrix.mul_apply,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (hf.det z).ne'),Matrix.one_apply]
  have E (b : Axis) :
      (∑ j, inv (f.X z) i j * (q (spatialD f.P z a) a b * q (f.X z) b j +
        q (f.P z) a b * ((q (spatialD f.X z a) b j +
          q (spatialD f.X z b) a j - q (spatialD f.X z j) a b)/2))) =
      q (spatialD f.P z a) a b * (if i=b then 1 else 0) +
        q (f.P z) a b * spatialLeviCivita f.X i a b z := by
    rw [← C b,spatialLeviCivita_eq_gamma _ hf.X,gamma]
    simp only [mul_sum,← mul_div_assoc,sum_div,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp only [E,sum_add_distrib]
  simp

theorem normal_covector_smooth (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) (j : Axis) :
    ContDiff ℝ ∞ (normalCovector s t j) :=
  (hs.mul (smooth_dx ht j)).sub (ht.mul (smooth_dx hs j))

private theorem covector_D (f : Fields) (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t)
    (z : SpaceTime) (i j : Axis) :
    spatialD (normalCovector s t j) z i =
      (s z * spatialHess f t i j z - t z * spatialHess f s i j z) +
      (spatialD s z i * spatialD t z j - spatialD t z i * spatialD s z j) +
      ∑ k, spatialLeviCivita f.X k i j z * normalCovector s t k z := by
  have E := (Gowdy.line_derivative (normal_covector_smooth hs ht j) z (direction i)).unique
    ((Gowdy.line_derivative (hs.mul (smooth_dx ht j)) z (direction i)).fun_sub
      (Gowdy.line_derivative (ht.mul (smooth_dx hs j)) z (direction i)))
  change spatialD (normalCovector s t j) z i =
    spatialD (fun p => s p * spatialD t p j) z i -
    spatialD (fun p => t p * spatialD s p j) z i at E
  have ds : ContDiff ℝ ∞ (fun p => spatialD s p j) := smooth_dx hs j
  have dt' : ContDiff ℝ ∞ (fun p => spatialD t p j) := smooth_dx ht j
  rw [E,spatialD_mul hs dt',spatialD_mul ht ds]
  simp only [spatialHess,normalCovector,mul_sub,sum_sub_distrib,mul_sum]
  have C (u v : Scalar) :
      (∑ k, spatialLeviCivita f.X k i j z * (u z * spatialD v z k)) =
        ∑ k, u z * (spatialLeviCivita f.X k i j z * spatialD v z k) :=
    sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [C s t,C t s]
  ring

private theorem anti_zero (P : V) (x y : Axis → ℝ) :
    (∑ i, ∑ j, q P i j * (x i * y j - y i * x j)) = 0 := by
  simp only [mul_sub,sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show q P j i = q P i j from congrFun (congrFun (q_symmetric _) i) j,mul_comm (x j)]

private theorem normal_flux_D (hf : RegularFields f) (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t)
    (z : SpaceTime) (i : Axis) :
    spatialD (fun y => 2 * ∑ j, q (f.P y) i j * normalCovector s t j y) z i =
      2 * (∑ j, q (spatialD f.P z i) i j * normalCovector s t j z) +
      2 * (∑ j, q (f.P z) i j * spatialD (normalCovector s t j) z i) := by
  have H (j : Axis) := (metric_cd hf.P i j).mul (normal_covector_smooth hs ht j)
  rw [spatialD_mul contDiff_const (ContDiff.sum (s:=univ) fun j _ => H j),
      show spatialD (fun _ => (2:ℝ)) z i = 0 by simp [spatialD], zero_mul,zero_add,
      dxsum _ H,← mul_add,← sum_add_distrib]
  exact congrArg (2*·) (sum_congr rfl fun j _ => by
    rw [spatialD_mul (metric_cd hf.P i j) (normal_covector_smooth hs ht j),
      metric_spatial f.P hf.P])

theorem normal_momentum_pairing (hk : κ ≠ 0) (hf : RegularFields f)
    (z : SpaceTime) (L : Axis → ℝ) :
    vol (f.X z) / κ * (∑ i, ∑ j, inv (f.X z) i j * L i *
        GaugeExample.vacuumMomentum f.X (admK κ f) j z) =
      (∑ i, ∑ j, q (spatialD f.P z i) i j * L j) +
      ∑ i, ∑ j, q (f.P z) i j * (∑ k, spatialLeviCivita f.X k i j z * L k) := by
  have E (i : Axis) :
      vol (f.X z) / κ * (∑ j, inv (f.X z) i j * L i *
        GaugeExample.vacuumMomentum f.X (admK κ f) j z) =
      (vol (f.X z) / κ * (∑ j, inv (f.X z) i j *
        GaugeExample.vacuumMomentum f.X (admK κ f) j z)) * L i := by
    simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [mul_sum]
  simp only [E,raised_vacuum_momentum hk hf,add_mul,sum_mul,sum_add_distrib]
  congr 1
  · rw [sum_comm]
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [mul_sum,mul_assoc]

/-- Pointwise normal variation. Antisymmetry removes the mixed first
derivatives of the smears against the symmetric tensor momentum. -/
theorem normal_divergence (hk : κ ≠ 0) (hf : RegularFields f)
    (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) (z : SpaceTime) :
    2 * (∑ i, ∑ j, q (f.P z) i j *
      (s z * spatialHess f t i j z - t z * spatialHess f s i j z)) =
    -2 * vol (f.X z) / κ * (∑ i, ∑ j, inv (f.X z) i j * normalCovector s t i z *
      GaugeExample.vacuumMomentum f.X (admK κ f) j z) +
    ∑ i, spatialD (fun y => 2 * ∑ j, q (f.P y) i j * normalCovector s t j y) z i := by
  rw [mul_div_assoc, mul_assoc (-2:ℝ),normal_momentum_pairing hk hf z
    (fun i => normalCovector s t i z)]
  simp only [normal_flux_D hf hs ht,covector_D f hs ht,mul_add,sum_add_distrib]
  simp only [← mul_sum]
  rw [anti_zero (f.P z) (spatialD s z) (spatialD t z)]
  ring

#print axioms normal_divergence
end EMKG.Full.Geometry.Charged.Jets.ADM
