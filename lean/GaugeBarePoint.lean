import GaugeBare

/-! Exact local decomposition into a normal constraint, a shift constraint,
the primary-momentum gauge density, and two explicit boundary currents. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact

variable {κ : ℝ} {f : Fields}

def ricciBoundaryCurrent (κ : ℝ) (f : Fields) (a : Axis) : Scalar := fun z =>
  ((∑ i, ∑ j, weight (f.X z) i j * spatialLeviCivita f.X a i j z) -
    ∑ i, ∑ k, weight (f.X z) i a * spatialLeviCivita f.X k i k z) / κ

def bareCurrent (κ : ℝ) (f : Fields) (a : Axis) : Scalar :=
  fun z => shiftCurrent f a z + ricciBoundaryCurrent κ f a z

namespace Bare
abbrev Entry (f : Fields) (u : Scalar) := Linked 0 (PeriodicFields f) u u

theorem weight_entry (hf : RegularFields f) (i j : Axis) :
    Entry f (fun z => weight (f.X z) i j) := by
  have E : ContDiff ℝ ∞ (fun z => weight (f.X z) i j) :=
    contDiff_iff_contDiffAt.mpr fun z =>
      ((cd_N hf.X.contDiffAt).mul (cd_vol hf.X.contDiffAt (hf.det z))).mul
        (cd_inv hf.X.contDiffAt (hf.det z) i j)
  exact ⟨E,E,fun _ _ _ => rfl,fun hp t x y h =>
    congrArg (fun u => weight u i j) (hp.X t x y h)⟩

theorem connection_entry (hf : RegularFields f) (k i j : Axis) :
    Entry f (spatialLeviCivita f.X k i j) :=
  ConstraintContact.Data.connection ⟨hf,hf,fun _ _ _ => rfl⟩ k i j

theorem first_entry (hf : RegularFields f) (a : Axis) :
    Entry f (fun z => ∑ i, ∑ j, weight (f.X z) i j * spatialLeviCivita f.X a i j z) :=
  Linked.sum fun i => Linked.sum fun j =>
    (weight_entry hf i j).mul (connection_entry hf a i j)

theorem second_entry (hf : RegularFields f) (a : Axis) :
    Entry f (fun z => ∑ i, ∑ k, weight (f.X z) i a * spatialLeviCivita f.X k i k z) :=
  Linked.sum fun i => Linked.sum fun k =>
    (weight_entry hf i a).mul (connection_entry hf k i k)

theorem ricci_entry (κ : ℝ) (hf : RegularFields f) (a : Axis) :
    Entry f (ricciBoundaryCurrent κ f a) :=
  ((first_entry hf a).sub (second_entry hf a)).div_const κ

private theorem dx_double {F : Axis → Axis → Scalar}
    (h : ∀ i j, ContDiff ℝ ∞ (F i j)) (a : Axis) (z : SpaceTime) :
    dx (fun w => ∑ i, ∑ j, F i j w) a z = ∑ i, ∑ j, spatialD (F i j) z a :=
  (Gowdy.line_derivative (ContDiff.sum (s:=univ) fun i _ =>
    ContDiff.sum (s:=univ) fun j _ => h i j) z (direction a)).unique
    (HasDerivAt.fun_sum (u:=univ) fun i _ => HasDerivAt.fun_sum (u:=univ) fun j _ =>
      Gowdy.line_derivative (h i j) z (direction a))

theorem ricci_current_dx (κ : ℝ) (hf : RegularFields f) (a : Axis) (z : SpaceTime) :
    dx (ricciBoundaryCurrent κ f a) a z =
      ((∑ i, ∑ j, spatialD (fun p => weight (f.X p) i j * spatialLeviCivita f.X a i j p) z a) -
        ∑ i, ∑ k, spatialD (fun p => weight (f.X p) i a * spatialLeviCivita f.X k i k p) z a) / κ := by
  apply (Gowdy.line_derivative (ricci_entry κ hf a).left z (direction a)).unique
  apply (((Gowdy.line_derivative (first_entry hf a).left z (direction a)).fun_sub
    (Gowdy.line_derivative (second_entry hf a).left z (direction a))).div_const κ).congr_deriv
  exact congrArg (· / κ) (congrArg₂ (· - ·)
    (dx_double (fun i j => ((weight_entry hf i j).mul (connection_entry hf a i j)).left) a z)
    (dx_double (fun i k => ((weight_entry hf i a).mul (connection_entry hf k i k)).left) a z))

private theorem reorder (F : Axis → Axis → Axis → ℝ) :
    (∑ a, ∑ i, ∑ j, F a i j) = ∑ i, ∑ j, ∑ a, F a i j := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem ricci_divergence (κ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    (∑ a, dx (ricciBoundaryCurrent κ f a) a z) =
      ricciBoundary (fun i j w => weight (f.X w) i j) (spatialLeviCivita f.X) z / κ := by
  simp only [ricci_current_dx κ hf,← sum_div,sum_sub_distrib,ricciBoundary,ricciBoundaryTerm]
  apply congrArg (· / κ)
  exact congrArg₂ (· - ·) (reorder _) sum_comm

end Bare

theorem curvature_boundary (κ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    curvature κ (f.X z) (spatialD f.X z) +
      N (f.X z) * vol (f.X z) * spatialScalar f.X z / κ =
      ∑ a, dx (ricciBoundaryCurrent κ f a) a z := by
  rw [curvature_eq_firstOrder κ f.X hf.X hf.det z,Bare.ricci_divergence κ hf z,
    ← ricci_plus_firstOrder _ _ (fun i j => (Bare.weight_entry hf i j).left)
      (fun k i j => (Bare.connection_entry hf k i j).left),← add_div,add_comm]
  simp only [weightedRicci,weight,spatialScalar,mul_sum,mul_assoc]

theorem bareCurrent_test (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) (i : Axis) :
    Test (bareCurrent κ f i) :=
  (shiftCurrent_test hf hp i).add
    (test (Bare.ricci_entry κ hf i).left ((Bare.ricci_entry κ hf i).periodic hp))

theorem full_pointwise (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    continuumDensity κ e μ (fieldJet f z) =
      admDensity κ e μ f z + gaugeDensity κ f z + ∑ i, dx (bareCurrent κ f i) i z := by
  have S (i : Axis) : ContDiff ℝ ∞ (shiftCurrent f i) :=
    contDiff_const.mul (ContDiff.sum fun j _ => (beta_smooth hf j).mul (piMixed_smooth hf i j))
  rw [density_split hk e μ hf,curvature_boundary κ hf]
  unfold bareCurrent
  simp only [fun i => sum_dx (S i) (Bare.ricci_entry κ hf i).left i z,
    sum_add_distrib,add_assoc]

theorem bare_pointwise (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (z : SpaceTime)
    (h : primaryZero f z) :
    continuumDensity κ e μ (fieldJet f z) =
      lapse f z * H κ e μ f z + (∑ i, beta f i z * M κ e f i z) +
        ∑ i, dx (bareCurrent κ f i) i z := by
  rw [full_pointwise hk e μ hf,gaugeDensity_zero κ h,add_zero]
  rfl

#print axioms full_pointwise
#print axioms bare_pointwise
end EMKG.Full.Geometry.Charged.Jets.ADM
