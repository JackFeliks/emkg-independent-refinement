import HomogeneousLaw
import GaugeVelocity

/-! The canonical first variation at zero momenta and matter. The configuration
and its first spatial derivatives are arbitrary, including lapse and shift. -/
noncomputable section
namespace EMKG.Full.Geometry
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

def vacuumJet (X : V) (Y : Axis → V) : OJet := ((X,0,Y,0),0)

def configurationPart (U : OJet) : OJet := ((U.1.1,0,U.1.2.2),0)
private def momentumPart (W : V) : OJet := ((0,W,0,0),0)
private def scalarPart (U : OJet) : OJet := (0,U.2.1,0,U.2.2.2.1,0)
private def electricPart (U : OJet) : OJet := (0,0,U.2.2.1,0,U.2.2.2.2)

private theorem split_test (U : OJet) :
    configurationPart U + momentumPart U.1.2.1 + scalarPart U + electricPart U = U := by
  rcases U with ⟨⟨X,P,Y,Z⟩,s,e,b,c⟩
  simp [configurationPart,momentumPart,scalarPart,electricPart]

private theorem even_tangent {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : B → ℝ) (a b : B) (hf : DifferentiableAt ℝ F a)
    (even : ∀ r : ℝ, F (a+(-r) • b) = F (a+r • b)) : fderiv ℝ F a b = 0 := by
  have H := homogeneous_line_change F a (-b) hf
  simp only [map_neg,smul_neg,← neg_smul,even] at H
  linarith [(homogeneous_line_change F a b hf).unique H]

private theorem scalar_even (κ e μ : ℝ) (X : V) (Y : Axis → V) (U : OJet) (r : ℝ) :
    continuumDensity κ e μ (vacuumJet X Y+(-r) • scalarPart U) =
      continuumDensity κ e μ (vacuumJet X Y+r • scalarPart U) := by
  simp [continuumDensity,vacuumJet,scalarPart,chargedD,dot,Pi.smul_apply,smul_eq_mul]

private theorem electric_even (κ e μ : ℝ) (X : V) (Y : Axis → V) (U : OJet) (r : ℝ) :
    continuumDensity κ e μ (vacuumJet X Y+(-r) • electricPart U) =
      continuumDensity κ e μ (vacuumJet X Y+r • electricPart U) := by
  simp [continuumDensity,vacuumJet,electricPart,chargedD,dot,Pi.smul_apply,smul_eq_mul]

def lapseTransport (X : V) (Y : Axis → V) := ∑ i, shift X i * N (Y i)

def shiftTransport (X : V) (Y : Axis → V) (i : Axis) :=
  (∑ j, shift X j * shift (Y j) i) + N X^2 * contractedSpatialGamma X Y i -
    N X * (∑ j, inv X i j * N (Y j))

def vacuumWork (X : V) (Y : Axis → V) (W : V) :=
  transport X W Y + N W * lapseTransport X Y + ∑ i, shift W i * shiftTransport X Y i

private theorem scale_q (r : ℝ) (W : V) (i j : Axis) : q (r • W) i j = r*q W i j := by
  simp [q,mul_div_assoc]

private theorem scale_mix (r : ℝ) (X W : V) (i j : Axis) : mix X (r • W) i j = r*mix X W i j := by
  simp only [mix,scale_q,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem momentum_curve (κ e μ : ℝ) (X : V) (Y : Axis → V) (W : V) :
    ∃ B : ℝ, ∀ r : ℝ,
      continuumDensity κ e μ (vacuumJet X Y+r • momentumPart W) =
        curvature κ X Y + r * vacuumWork X Y W + r^2 * B := by
  let Z := N X * κ / vol X * ((∑ i, ∑ j, mix X W i j * mix X W j i) - tr X W ^ 2 / 2)
  let L := -κ * N X^2 / (2*vol X) * tr X W + κ * N X^3 / (8*vol X) * N W
  let B := fun i => κ * N X^3 / (2*vol X) * ∑ j, inv X i j * shift W j
  refine ⟨Z + N W*L - ∑ i, shift W i*B i,?_⟩
  intro r
  have n : N (r • W) = r*N W := rfl
  have s (i : Axis) : shift (r • W) i = r*shift W i := rfl
  have t : tr X (r • W) = r*tr X W := by simp only [tr,scale_mix,Finset.mul_sum]
  have kin : kinetic κ X (r • W) = r^2*Z := by
    unfold kinetic Z
    simp only [scale_mix,t]
    simp only [Fin.sum_univ_succ]
    ring
  have trans : transport X (r • W) Y = r*transport X W Y := by
    simp only [transport,scale_q,Finset.mul_sum,mul_assoc]
  have drive : driver κ X (r • W) Y =
      r*(N W*lapseTransport X Y+∑ i,shift W i*shiftTransport X Y i) +
        r^2*(N W*L-∑ i,shift W i*B i) := by
    unfold driver lapseTransport shiftTransport contractedSpatialGamma L B
    simp only [s,n,t,Fin.sum_univ_succ]
    ring
  simp only [continuumDensity,vacuumJet,momentumPart,Prod.smul_mk,Prod.mk_add_mk,
    smul_zero,add_zero,zero_add,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,
    chargedD,dot,mul_zero,sub_zero,Finset.sum_const_zero,zero_div,
    kin,trans,drive,vacuumWork]
  ring

theorem vacuum_variation (κ e μ : ℝ) (X : V) (Y : Axis → V) (U : OJet)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    fderiv ℝ (continuumDensity κ e μ) (vacuumJet X Y) U =
      fderiv ℝ (continuumDensity κ e μ) (vacuumJet X Y) (configurationPart U) +
        vacuumWork X Y U.1.2.1 := by
  have diff : DifferentiableAt ℝ (continuumDensity κ e μ) (vacuumJet X Y) := by
    rw [density_zero]
    exact ((oDensity_smooth κ e μ 0 _ hd hn).comp _ identify.contDiff.contDiffAt).differentiableAt (by simp)
  have scalar := even_tangent _ _ _ diff (scalar_even κ e μ X Y U)
  have electric := even_tangent _ _ _ diff (electric_even κ e μ X Y U)
  obtain ⟨B,hB⟩ := momentum_curve κ e μ X Y U.1.2.1
  have mom := homogeneous_line_change _ _ (momentumPart U.1.2.1) diff
  simp only [hB] at mom
  have t := hasDerivAt_id' (0:ℝ)
  have d := (((t.mul_const (vacuumWork X Y U.1.2.1)).const_add (curvature κ X Y)).fun_add ((t.pow 2).mul_const B))
  have D := mom.unique d
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_zero,zero_mul,add_zero,one_mul] at D
  calc
    _ = _ := congrArg (fderiv ℝ (continuumDensity κ e μ) (vacuumJet X Y)) (split_test U).symm
    _ = _ := by simp only [map_add,scalar,electric,D,add_zero]

#print axioms vacuum_variation
end EMKG.Full.Geometry
