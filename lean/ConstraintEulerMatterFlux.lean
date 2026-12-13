import ConstraintPlanarGeometryBase
import ConstraintPlanarMatterCalcBase
import IsoDifferential
import HomogeneousLaw

/-! Full local matter variation on a longitudinal background.
All scalar, vector, electric, gradient and ordered curl coordinates
are varied independently before evaluating their coefficients. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Physical ScalarVariation Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

structure MatterSlice (f : Fields) (a R n b u d : SpaceTime → ℝ) : Prop where
  regular : RegularFields f
  metric : MetricData f.X a R u d
  sn : ContDiff ℝ ∞ n
  sb : ContDiff ℝ ∞ b
  lapse : ∀ z, N (f.X z) = n z * vol (f.X z)
  longitudinal : ∀ z i, shift (f.X z) i = if i=0 then b z else 0
  At : ∀ i, i ≠ 0 → f.A i = 0
  Et : ∀ i, i ≠ 0 → f.E i = 0
  transA : ∀ z i, i ≠ 0 → spatialD (f.A 0) z i = 0
  transPhi : ∀ z i, i ≠ 0 → spatialD f.φ z i = 0

namespace MatterSlice

def axis {U : Type} [Zero U] (v : U) (i : Axis) := if i=0 then v else 0

def scalarFlux (Q n b : ℝ) (p y : Plane) := (n*Q) • y + b • p

def phiForce (a Q n A e μ : ℝ) (φ F : Plane) : Plane :=
  (n*a*Q*μ^2*φ.1 + e*A*F.2,n*a*Q*μ^2*φ.2 - e*A*F.1)

def coefficients (a Q n b A E e μ : ℝ) (φ p y : Plane) : OJet :=
  let F := scalarFlux Q n b p y
  (0,(phiForce a Q n A e μ φ F,phiT n b p y),
    (axis (e*charge F φ),axis (n*a*E)),(0,axis F),axis (axis (b*E)))

private def slice (g : GJet) (A E : ℝ) (φ p D : Plane) : OJet :=
  (g,(φ,p),(axis A,axis E),(0,axis D),0)

private def energyVar (C a R v n b A E e μ : ℝ) (φ p D : Plane) (U : OJet) :=
  let φ₁ := affine φ.1 U.2.1.1.1
  let φ₂ := affine φ.2 U.2.1.1.2
  let π₁ := affine p.1 U.2.1.2.1
  let π₂ := affine p.2 U.2.1.2.2
  let eA := fun i => const e * affine (axis A i) (U.2.2.1.1 i)
  let w₁ := fun i => affine (axis D i).1 (U.2.2.2.1.2 i).1 - eA i * φ₂
  let w₂ := fun i => affine (axis D i).2 (U.2.2.2.1.2 i).2 + eA i * φ₁
  let B := fun i j => affine 0 (U.2.2.2.2 i j)
  let F := fun i => affine (axis E i) (U.2.2.1.2 i)
  let q := Gowdy.diag3 a R R
  let h := Gowdy.diag3 a⁻¹ R⁻¹ R⁻¹
  const C + (const (n*v) *
    (((sum fun i => sum fun k => const (q i k) * F i * F k) + (π₁*π₁+π₂*π₂)) *
      const (2*v)⁻¹ +
     const (v/4) * (sum fun i => sum fun j => sum fun k => sum fun l =>
      const (h i k * h j l) * B i j * B k l) +
     const (v/2) * ((sum fun i => sum fun j =>
       const (h i j) * (w₁ i * w₁ j + w₂ i * w₂ j)) + const (μ^2) * (φ₁*φ₁+φ₂*φ₂))) +
     sum fun i => const (axis b i) * ((sum fun j => F j * B i j) + (π₁*w₁ i + π₂*w₂ i)))

private theorem energy_curve (κ a R n b A E e μ : ℝ) (g : GJet) (φ p D : Plane) (U : OJet)
    (hq : q g.1 = Gowdy.diag3 a R R) (hi : (q g.1)⁻¹ = Gowdy.diag3 a⁻¹ R⁻¹ R⁻¹)
    (hn : N g.1 = n * vol g.1) (hs : shift g.1 = axis b) :
    (fun r : ℝ => continuumDensity κ e μ (slice g A E φ p D + r • ((0,U.2) : OJet))) =
      (energyVar (kinetic κ g.1 g.2.1 + curvature κ g.1 g.2.2.1 +
        transport g.1 g.2.1 g.2.2.1 + driver κ g.1 g.2.1 g.2.2.1)
        a R (vol g.1) n b A E e μ φ p D U).curve := by
  have I (i j : Axis) : inv g.1 i j = Gowdy.diag3 a⁻¹ R⁻¹ R⁻¹ i j := by rw [inv,hi]
  funext r
  simp only [continuumDensity,slice,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,zero_add,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,
    hn,hs,I,hq,chargedD,dot,energyVar,curve_sum,curve_add,curve_sub,curve_mul,curve_const,
    curve_affine,div_eq_mul_inv]

private theorem energy_slope (C a R v n b A E e μ : ℝ) (φ p D : Plane) (U : OJet)
    (ha : a ≠ 0) (hv : v ≠ 0) :
    (energyVar C a R v n b A E e μ φ p D U).slope =
      odot (coefficients a (v^2/a) n b A E e μ φ p (chargedD e A φ D)) U := by
  simp (config := {decide := true}) [energyVar,Fin.sum_univ_three,axis,Gowdy.diag3,
    odot,coefficients,phiForce,scalarFlux,phiT,charge,dot,chargedD]
  field_simp
  ring

variable {f : Fields} {a R n b u d : SpaceTime → ℝ} (h : MatterSlice f a R n b u d)
include h

theorem curl_zero (z : SpaceTime) (i j : Axis) :
    spatialD (f.A j) z i - spatialD (f.A i) z j = 0 := by
  have H (k : Axis) (hk : k ≠ 0) (c : Axis) : spatialD (f.A k) z c = 0 := by
    simp [h.At k hk,spatialD]
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · simp [hj]
    · rw [H j hj,h.transA z j hj,sub_self]
  · by_cases hj : j=0
    · subst j
      rw [H i hi,h.transA z i hi,sub_self]
    · rw [H i hi,H j hj,sub_self]

private theorem jet_slice (z : SpaceTime) :
    fieldJet f z = slice (fieldJet f z).1 (f.A 0 z) (f.E 0 z)
      (f.φ z) (f.p z) (dx f.φ 0 z) := by
  have A : (fun i => f.A i z) = axis (f.A 0 z) := by
    funext i
    by_cases hi : i=0
    · simp [hi,axis]
    · simp [h.At i hi,axis,hi]
  have E : (fun i => f.E i z) = axis (f.E 0 z) := by
    funext i
    by_cases hi : i=0
    · simp [hi,axis]
    · simp [h.Et i hi,axis,hi]
  have D : spatialD f.φ z = axis (dx f.φ 0 z) := by
    funext i
    by_cases hi : i=0
    · subst i
      exact (if_pos rfl).symm
    · rw [h.transPhi z i hi,axis,if_neg hi]
  have C : (fun i j => spatialD (f.A j) z i - spatialD (f.A i) z j) = 0 :=
    funext fun i => funext (h.curl_zero z i)
  simp only [fieldJet,slice,A,E,D,C]

theorem work (κ e μ : ℝ) (z : SpaceTime) (U : OJet) :
    odot (continuumFlux κ e μ f z) (0,U.2) =
      odot (coefficients (a z) (R z ^ 2) (n z) (b z) (f.A 0 z) (f.E 0 z) e μ (f.φ z)
        (f.p z) (covX e (f.A 0) f.φ z)) U := by
  let g := (fieldJet f z).1
  let C := kinetic κ g.1 g.2.1 + curvature κ g.1 g.2.2.1 +
    transport g.1 g.2.1 g.2.2.1 + driver κ g.1 g.2.1 g.2.2.1
  have H := homogeneous_line_change _ _ ((0,U.2) : OJet)
    ((continuumDensity_smooth κ e μ f h.regular z).differentiableAt (by simp))
  have J := energy_curve κ (a z) (R z) (n z) (b z) (f.A 0 z) (f.E 0 z) e μ g
    (f.φ z) (f.p z) (dx f.φ 0 z) U (h.metric.metric z) (h.metric.inverse z)
    (h.lapse z) (funext (h.longitudinal z))
  rw [← h.jet_slice z] at J
  rw [J] at H
  have K := energy_slope C (a z) (R z) (vol (f.X z)) (n z) (b z) (f.A 0 z) (f.E 0 z) e μ
    (f.φ z) (f.p z) (dx f.φ 0 z) U (h.metric.posA z).ne' (h.metric.volume_pos z).ne'
  rw [h.metric.volume_sq,mul_div_cancel_left₀ _ (h.metric.posA z).ne'] at K
  rw [continuumFlux,represent_pair]
  exact (H.unique (ScalarVariation.tangent _)).trans K

theorem flux (κ e μ : ℝ) (z : SpaceTime) :
    (continuumFlux κ e μ f z).2 =
      (coefficients (a z) (R z ^ 2) (n z) (b z) (f.A 0 z) (f.E 0 z) e μ (f.φ z)
        (f.p z) (covX e (f.A 0) f.φ z)).2 := by
  suffices ((0,(continuumFlux κ e μ f z).2) : OJet) =
      coefficients (a z) (R z ^ 2) (n z) (b z) (f.A 0 z) (f.E 0 z) e μ (f.φ z)
        (f.p z) (covX e (f.A 0) f.φ z) by
    have H := congrArg Prod.snd this
    exact H
  apply odot_ext
  intro U
  rw [← h.work κ e μ z U]
  simp [odot]

#print axioms work
#print axioms flux
end MatterSlice
end EMKG.Full.Geometry.Charged.Jets.Planar
