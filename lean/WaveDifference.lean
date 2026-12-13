import WaveCoefficient

/-! Exact difference of the two first variations on physical directions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 540000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}


namespace DriverWave


def Pure (P : V) := N P = 0 ∧ shift P = 0

theorem pure_part (P : V) : Pure (metricPart P) :=
  ⟨rfl,shift_packInitial _ _ _⟩

theorem pure_add {W : V} (h : Pure W) (P : V) (r : ℝ) :
    N (P+r • W) = N P ∧ shift (P+r • W) = shift P := by
  constructor
  · change N P + r * N W = _
    rw [h.1,mul_zero,add_zero]
  · funext i
    change shift P i + r * shift W i = _
    rw [h.2,Pi.zero_apply,mul_zero,add_zero]

theorem diff_density (κ e μ : ℝ) (J L : OJet)
    (Q : J.1.1 = L.1.1) (Y : J.1.2.2.1 = L.1.2.2.1) (D : J.2 = L.2)
    (P : q J.1.2.1 = q L.1.2.1) (Z : Pure L.1.2.1) :
    continuumDensity κ e μ J - continuumDensity κ e μ L =
      driver κ J.1.1 J.1.2.1 J.1.2.2.1 := by
  have E : driver κ L.1.1 L.1.2.1 L.1.2.2.1 = 0 := by
    simp [driver,Z.1,Z.2]
  simp only [continuumDensity,E,Q,Y,D,kinetic,transport,tr,mix,P]
  exact (show ∀ x y v : ℝ, x + v + y - (x + 0 + y) = v by intros; ring) _ _ _

theorem driver_coeff (κ : ℝ) (p : GPoint) :
    driver κ p.1 p.2.1 p.2.2 =
      N p.2.1 * coeff κ none p + ∑ i, shift p.2.1 i * coeff κ (some i) p := rfl

theorem line_diff (κ e μ : ℝ) (f u : Fields) (z : SpaceTime) (U : Pure (u.P z)) (r : ℝ) :
    continuumDensity κ e μ (fieldJet f z + r • fieldJet u z) -
      continuumDensity κ e μ (fieldJet (erase f) z + r • fieldJet u z) =
    πN f z * coeff κ none (jetG f z + r • jetG u z) +
      ∑ i, πB f i z * coeff κ (some i) (jetG f z + r • jetG u z) := by
  have P : q (f.P z + r • u.P z) = q ((erase f).P z + r • u.P z) := by
    ext i j
    rw [q_add_line,q_add_line,erase_q]
  have Z : Pure ((erase f).P z + r • u.P z) := by
    rw [Pure,(pure_add U _ _).1,(pure_add U _ _).2]
    exact ⟨(erase_primary f z).1,funext (erase_primary f z).2⟩
  rw [diff_density κ e μ (fieldJet f z + r • fieldJet u z)
    (fieldJet (erase f) z + r • fieldJet u z) rfl rfl rfl P Z]
  have E := driver_coeff κ (jetG f z + r • jetG u z)
  have N0 : N (jetG f z + r • jetG u z).2.1 = πN f z := (pure_add U (f.P z) r).1
  have B0 : shift (jetG f z + r • jetG u z).2.1 = shift (f.P z) := (pure_add U (f.P z) r).2
  rw [N0,B0] at E
  exact E

theorem work_line (κ e μ : ℝ) (hf : RegularFields f) (u : Fields) (z : SpaceTime) :
    HasDerivAt (fun r : ℝ => continuumDensity κ e μ (fieldJet f z + r • fieldJet u z))
      (work κ e μ f u z) 0 := by
  unfold work continuumFlux
  rw [represent_pair]
  exact homogeneous_line_change _ _ _ ((continuumDensity_smooth κ e μ f hf z).differentiableAt
    (by simp))

theorem work_diff (κ e μ : ℝ) (hf : RegularFields f) (u : Fields) (z : SpaceTime)
    (U : Pure (u.P z)) :
    work κ e μ f u z - work κ e μ (erase f) u z =
      ∑ a, prim f a z * coeffD κ f a z (jetG u z) := by
  have J (a : Option Axis) := homogeneous_line_change (coeff κ a) (jetG f z) (jetG u z)
    ((coeff_smooth κ a (jetG f z) (hf.det z)).differentiableAt (by simp))
  have D := (work_line κ e μ hf u z).fun_sub (work_line κ e μ (erase_regular hf) u z)
  simp_rw [line_diff κ e μ f u z U] at D
  rw [Fintype.sum_option]
  exact D.unique (((J none).const_mul (πN f z)).fun_add (HasDerivAt.fun_sum
    (u:=Finset.univ) fun i _ => (J (some i)).const_mul (πB f i z)))

#print axioms work_diff

end DriverWave

end ADM

end EMKG.Full.Geometry.Charged.Jets
