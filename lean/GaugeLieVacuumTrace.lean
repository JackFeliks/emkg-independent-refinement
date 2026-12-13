import GaugeMetricPalatini
import GaugeCovCalc

/-! Contracting the linearized connection in the normal direction.
Only the connection on the first lower index of K is needed because
the second lower-index terms cancel on antisymmetrization. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace VacuumTrace
open Cov Finset
variable {f : Fields}

abbrev k (κ : ℝ) (f : Fields) (i j : Axis) : Scalar := fun z => admK κ f z i j

def firstD (κ : ℝ) (f : Fields) (m i j : Axis) (z : SpaceTime) :=
  dx (k κ f i j) m z - ∑ b, chr f b m i z * k κ f b j z

def lowD (κ : ℝ) (f : Fields) (a i j : Axis) (z : SpaceTime) :=
  dx (k κ f j a) i z + dx (k κ f i a) j z - dx (k κ f i j) a z -
    2 * ∑ b, chr f b i j z * k κ f b a z

theorem ksym (κ : ℝ) (f : Fields) (i j : Axis) : k κ f i j = k κ f j i :=
  funext fun _ => congrFun (congrFun (Planar.admK_symmetric _ _ _) j) i

private theorem low_difference (κ : ℝ) (f : Fields) (a i j : Axis) (z : SpaceTime) :
    lowD κ f a i j z - lowD κ f j a i z =
      2 * (firstD κ f j i a z - firstD κ f a i j z) := by
  unfold lowD firstD
  rw [ksym κ f a j,ksym κ f a i]
  have C : (∑ b, chr f b i j z * k κ f b a z) =
      ∑ b, chr f b j i z * k κ f b a z := by
    exact sum_congr rfl fun b _ => by rw [csym f b i j]
  rw [C]
  ring

private theorem normal_matrix (κ : ℝ) (f : Fields) (z : SpaceTime) (i j : Axis) :
    q (normalVelocity κ f z) i j = 2*k κ f i j z := by
  have E : ((2:ℝ) • admK κ f z).transpose = (2:ℝ) • admK κ f z := by
    rw [Matrix.transpose_smul,Planar.admK_symmetric]
  rw [normalVelocity,q_packInitial _ E]
  rfl

private theorem D_matrix (κ : ℝ) (hf : RegularFields f) (z : SpaceTime) (m i j : Axis) :
    q (spatialD (normalVelocity κ f) z m) i j = 2*dx (k κ f i j) m z := by
  rw [← metric_spatial _ (normalVelocity_smooth κ hf)]
  have C : (fun w => q (normalVelocity κ f w) i j) = fun w => 2 * k κ f i j w :=
    funext fun w => normal_matrix κ f w i j
  rw [C]
  change dx (fun w => 2*k κ f i j w) m z = _
  rw [product_dx contDiff_const (admK_smooth κ hf i j),
    show dx (fun _ => (2:ℝ)) m z = 0 by simp [dx,spatialD],zero_mul,zero_add]

theorem normal_connection (κ : ℝ) (hf : RegularFields f) (z : SpaceTime) (a i j : Axis) :
    connLinear f.X (normalVelocity κ f) a i j z =
      ∑ b, Cov.y f a b z * lowD κ f b i j z := by
  unfold connLinear
  apply sum_congr rfl
  intro b _
  have K : (∑ l, q (normalVelocity κ f z) b l * spatialLeviCivita f.X l i j z) =
       2 * ∑ l, chr f l i j z * k κ f l b z := by
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    rw [normal_matrix,ksym κ f b l]
    unfold chr
    ring
  rw [K,D_matrix κ hf,D_matrix κ hf,D_matrix κ hf]
  unfold lowD Cov.y
  ring

theorem normal_trace (κ : ℝ) (hf : RegularFields f) (a : Axis) (z : SpaceTime) :
    connTrace f.X (connLinear f.X (normalVelocity κ f)) a z =
      2 * ∑ l, Cov.y f a l z * ∑ j, ∑ i, Cov.y f j i z *
        (firstD κ f j i l z - firstD κ f l i j z) := by
  have Y (i j : Axis) : Cov.y f i j z = Cov.y f j i z := by
    have H : ((q (f.X z))⁻¹).transpose = (q (f.X z))⁻¹ := by
      rw [Matrix.transpose_nonsing_inv,q_symmetric]
    exact congrFun (congrFun H j) i
  have L (i j : Axis) : Cov.y f i j z * (∑ l, Cov.y f a l z * lowD κ f l i j z) =
      ∑ l, Cov.y f a l z * (Cov.y f j i z * lowD κ f l i j z) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    rw [Y i j]
    ring
  have W : (∑ i, ∑ j, Cov.y f i j z*(∑ l, Cov.y f a l z * lowD κ f l i j z)) =
      ∑ l, Cov.y f a l z * ∑ j, ∑ i, Cov.y f j i z * lowD κ f l i j z := by
    rw [sum_comm]
    simp only [L]
    have K (j) : (∑ i, ∑ l, Cov.y f a l z * (Cov.y f j i z * lowD κ f l i j z)) =
        ∑ l, ∑ i, Cov.y f a l z * (Cov.y f j i z * lowD κ f l i j z) := sum_comm
    simp only [K]
    rw [sum_comm]
    simp only [mul_sum]
  have V (i) : (∑ j, Cov.y f i a z * ∑ l, Cov.y f j l z * lowD κ f l i j z) =
      Cov.y f a i z * ∑ j, ∑ l, Cov.y f j l z * lowD κ f j i l z := by
    rw [← mul_sum,Y i a]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by rw [Y l j]
  change (∑ i, ∑ j, (Cov.y f i j z * connLinear f.X (normalVelocity κ f) a i j z -
      Cov.y f i a z * connLinear f.X (normalVelocity κ f) j i j z)) = _
  simp only [normal_connection κ hf,sum_sub_distrib,V]
  rw [W,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [← mul_sub]
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [← mul_sub,low_difference]
  ring

#print axioms normal_trace
end VacuumTrace
end EMKG.Full.Geometry.Charged.Jets.ADM
