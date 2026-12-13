import ScalarBridgeFlux

/-! Simultaneous variations of the scalar value, momentum and all three
spatial gradients. The derivative is taken on the independent jet before
integration by parts, using the full continuum density. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}


namespace KG
private theorem dot_line (x y b c : Plane) :
    HasDerivAt (fun r : ℝ => dot (x + r • b) (y + r • c)) (dot b y + dot c x) 0 := by
  have affine_tangent (a d : Plane) : HasDerivAt (fun r : ℝ => a + r • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add a
  have B : HasDerivAt (fun r : ℝ => (x + r • b).1) b.1 0 := (affine_tangent x b).fst
  have C : HasDerivAt (fun r : ℝ => (x + r • b).2) b.2 0 := (affine_tangent x b).snd
  apply ((B.fun_mul (affine_tangent y c).fst).fun_add
    (C.fun_mul (affine_tangent y c).snd)).congr_deriv
  simp [dot]
  ring


private theorem dot_add (p q w : Plane) : dot (p+q) w = dot p w + dot q w := by
  simp [dot]
  ring

private theorem dot_flip (p q : Plane) : dot p q = dot q p := by unfold dot; ring

private theorem dot_D (e A : ℝ) (p u d : Plane) :
    dot ((e*A) • (p.2,-p.1)) u + dot p d = dot p (chargedD e A u d) := by
  simp [dot,chargedD]
  ring

theorem slope_eq (e μ : ℝ) (f : Fields) (z : SpaceTime) (u w : Plane) (d : Axis → Plane) :
    let D (i : Axis) := chargedD e (f.A i z) u (d i)
    slope e μ f z u w d =
      lapse f z * (dot w (f.p z) / volume f z +
        volume f z * ((∑ i, ∑ j, inv (f.X z) i j * dot (normalGradient e f z j) (D i))
          + μ^2*dot u (f.φ z))) +
      ∑ i, beta f i z * (dot w (normalGradient e f z i) + dot (D i) (f.p z)) := by
  let D (i : Axis) := chargedD e (f.A i z) u (d i)
  have E : slope e μ f z u w d =
      dens f z * μ^2 * dot (f.φ z) u + dot (kgSpeed e f z) w +
      ∑ i, dot (kgFlux e f i z) (D i) := by
    simp only [slope,kgForce,dot_add,scalar_dot_sum,scalar_dot_scale]
    have K (i : Axis) := dot_D e (f.A i z) (kgFlux e f i z) u (d i)
    simp only [scalar_dot_scale] at K
    simp only [D,← K,sum_add_distrib]
    ring
  dsimp only
  rw [E]
  simp only [kgSpeed,kgFlux,normalScalarFlux,dot_add,scalar_dot_sum,scalar_dot_scale,
    show vol (f.X z) = volume f z from rfl,
    fun i => dot_flip (normalGradient e f z i) w, dot_flip (f.p z) w,
    dot_flip (f.φ z) u, fun i => dot_flip (f.p z) (D i),dens]
  simp only [mul_add,sum_add_distrib,← mul_sum,D]
  ring

theorem variation_rate (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime)
    (u w : Plane) (d : Axis → Plane) :
    HasDerivAt (fun r : ℝ => continuumDensity κ e μ (fieldJet f z + r • variation u w d))
      (slope e μ f z u w d) 0 := by
  let X := f.X z
  let P := f.P z
  let Y := spatialD f.X z
  let c := kinetic κ X P + curvature κ X Y + transport X P Y + driver κ X P Y
  let V := vol X
  let D (i : Axis) := chargedD e (f.A i z) u (d i)
  let B := normalMagnetic f z
  let electric := ∑ i, ∑ j, q X i j * f.E i z * f.E j z
  let magnetic := V/4 * ∑ i, ∑ j, ∑ k, ∑ l, inv X i k * inv X j l * B i j * B k l
  let b (i : Axis) := ∑ j, f.E j z * B i j
  have K := scalar_kinetic X (normalGradient e f z) D
  have P₁ := (dot_line (f.p z) (f.p z) w w).const_add electric
  have P₂ := (dot_line (f.φ z) (f.φ z) u u).const_mul (μ^2)
  have N₁ := (((P₁.div_const (2*V)).add_const magnetic).fun_add
    ((K.fun_add P₂).const_mul (V/2))).const_mul (N X)
  have S := HasDerivAt.fun_sum (u:=univ) fun i _ =>
    ((dot_line (f.p z) (normalGradient e f z i) w (D i)).const_add (b i)).const_mul (shift X i)
  have H := (N₁.fun_add S).const_add c
  have E (i) (r : ℝ) : chargedD e (f.A i z) (f.φ z + r • u) (spatialD f.φ z i + r • d i) =
      normalGradient e f z i + r • D i := by
    ext <;> simp [normalGradient,chargedD,D] <;> ring
  simp only [continuumDensity,fieldJet,variation,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,E]
  apply H.congr_deriv
  rw [slope_eq]
  have hv : V ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  change N X * _ + _ = N X * (dot w (f.p z) / V + V * _) + _
  field_simp
  simp only [D,X,beta]
  ring

theorem jet_work (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime)
    (u w : Plane) (d : Axis → Plane) :
    odot (continuumFlux κ e μ f z) (variation u w d) = slope e μ f z u w d := by
  rw [continuumFlux,represent_pair]
  exact (homogeneous_line_change _ _ (variation u w d)
    ((continuumDensity_smooth κ e μ f hf z).differentiableAt (by simp))).unique
    (variation_rate κ e μ hf z u w d)

end KG
#print axioms KG.jet_work
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
