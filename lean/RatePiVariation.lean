import ConstraintClosure

/-! Gravitational momentum variation of the smeared normal constraint
on the entire regular phase space. A quadratic identity is exact in
the variation parameter, so no interchange of an improper limit with
the spatial integral is required. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical MeasureTheory
open scoped Matrix ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

/-- Integrate a pointwise polynomial of degree at most two exactly.
Continuity of the coefficients follows from three evaluations. -/
theorem quadratic_integral {A : ℝ → Scalar} {L Q : Scalar} (C : ∀ r, Continuous (A r))
    (E : ∀ r z, A r z = A 0 z + r*L z + r^2*Q z) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral (A r) t) (spatialIntegral L t) 0 := by
  have CL : Continuous L := by
    have H : L = fun z => (A 1 z - A (-1) z)/2 := by
      funext z
      rw [E 1 z,E (-1) z]
      ring
    rw [H]
    exact ((C 1).sub (C (-1))).div_const 2
  have CQ : Continuous Q := by
    have H : Q = fun z => A 1 z - A 0 z - L z := by
      funext z
      rw [E 1 z]
      ring
    rw [H]
    exact ((C 1).sub (C 0)).sub CL
  have line (r : ℝ) : spatialIntegral (A r) t = spatialIntegral (A 0) t +
      r*spatialIntegral L t + r^2*spatialIntegral Q t := by
    have B : Continuous (fun z => r*L z) := continuous_const.mul CL
    have D : Continuous (fun z => r^2*Q z) := continuous_const.mul CQ
    have U : Continuous (fun z => A 0 z + r*L z) := (C 0).add B
    rw [funext (E r),spatialIntegral_add U D,spatialIntegral_add (C 0) B]
    simp only [spatialIntegral,integral_const_mul]
  rw [funext line]
  have dr := hasDerivAt_id' (0:ℝ)
  apply (((dr.mul_const (spatialIntegral L t)).const_add (spatialIntegral (A 0) t)).fun_add
    ((dr.pow 2).mul_const (spatialIntegral Q t))).congr_deriv
  norm_num

def piVariation (f : Fields) (W : SpaceTime → V) (r : ℝ) : Fields :=
  { f with P := fun z => f.P z + r • W z }

variable {f : Fields} {W : SpaceTime → V} {κ : ℝ} {s : Scalar}

theorem piVariation_regular (hf : RegularFields f) (hW : ContDiff ℝ ∞ W) (r : ℝ) :
    RegularFields (piVariation f W r) :=
  ⟨hf.X,hf.P.add ((contDiff_const (c:=r)).smul hW),hf.A,hf.φ,hf.E,hf.p,hf.det,hf.lapse⟩

theorem piVariation_periodic (hp : PeriodicFields f) (pW : FieldPeriodic W) (r : ℝ) :
    PeriodicFields (piVariation f W r) := by
  refine ⟨hp.X,?_,hp.A,hp.φ,hp.E,hp.p⟩
  intro t x y h
  simp only [piVariation,hp.P t x y h,pW t x y h]

private theorem pi_affine (P U : V) (r : ℝ) : q (P+r • U) = q P + r • q U := by
  ext i j
  simp [q,add_div,mul_div_assoc]

private theorem kinetic_smeared (κ : ℝ) (f : Fields) (z : SpaceTime) (s : ℝ) (U : V) (r : ℝ) :
    s*kinN κ (f.X z) (f.P z+r • U) = s*kinN κ (f.X z) (f.P z) +
      r*(normalP κ f z s * q U).trace + r^2*(s*kinN κ (f.X z) U) := by
  let X := q (f.X z)
  let P := q (f.P z)
  let Y := q U
  let C := κ / vol (f.X z)
  have K (R : V) : kinN κ (f.X z) R =
      C * (((X*q R)*(X*q R)).trace - (X*q R).trace^2 / 2) := rfl
  have B : normalP κ f z s = (2*s) • (C • (X*P*X - ((X*P).trace/2) • X)) := rfl
  rw [K,K,K,B,pi_affine]
  change s*(C * (((X*(P+r • Y))*(X*(P+r • Y))).trace - (X*(P+r • Y)).trace^2/2)) =
    s*(C * (((X*P)*(X*P)).trace - (X*P).trace^2/2)) +
    r*((2*s) • (C • (X*P*X - ((X*P).trace/2) • X))*Y).trace +
    r^2*(s*(C*(((X*Y)*(X*Y)).trace-(X*Y).trace^2/2)))
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm (X*Y) (X*P),Matrix.mul_assoc (X*P) X Y]
  ring

/-- Matter and spatial scalar curvature are exactly constant along this line. -/
theorem normalP_expansion (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (s : Scalar) (hW : ContDiff ℝ ∞ W) (r : ℝ) (z : SpaceTime) :
    s z * H κ e μ (piVariation f W r) z = s z * H κ e μ f z +
      r*(normalP κ f z (s z) * q (W z)).trace + r^2*(s z * kinN κ (f.X z) (W z)) := by
  rw [← normal_density κ e μ hk (piVariation_regular hf hW r),← normal_density κ e μ hk hf]
  have A : normalMatterEnergy e μ (piVariation f W r) z = normalMatterEnergy e μ f z := rfl
  rw [A]
  simp only [piVariation]
  rw [mul_add,mul_sub,kinetic_smeared]
  ring

theorem normalP_variation (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hs : Continuous s) (hW : ContDiff ℝ ∞ W) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral (fun z => s z * H κ e μ (piVariation f W r) z) t)
      (spatialIntegral (fun z => (normalP κ f z (s z) * q (W z)).trace) t) 0 := by
  refine quadratic_integral (A := fun r z => s z * H κ e μ (piVariation f W r) z)
    (Q := fun z => s z * kinN κ (f.X z) (W z))
    (fun r => hs.mul (H_smooth κ e μ (piVariation_regular hf hW r)).continuous) ?_ t
  intro r z
  rw [normalP_expansion hk e μ hf s hW r z,normalP_expansion hk e μ hf s hW 0 z]
  ring

/-- Projection to the six spatial components of the momentum.
The four primary momenta remain unchanged. -/
def piPure (W : SpaceTime → V) : SpaceTime → V := fun z => packInitial (q (W z),0,0)

theorem piPure_smooth (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (piPure W) := by
  have h : ContDiff ℝ ∞ (fun z i j => q (W z) i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      contDiff_iff_contDiffAt.mpr fun _ => cd_q hW.contDiffAt i j
  exact packInitial.contDiff.comp (h.prodMk (contDiff_const (c:=((0,0) : ℝ × Spatial))))

theorem piPure_periodic (pW : FieldPeriodic W) : FieldPeriodic (piPure W) := by
  intro t x y h
  rw [piPure,piPure,pW t x y h]

theorem piPure_components (W : SpaceTime → V) (z : SpaceTime) :
    q (piPure W z) = q (W z) ∧ N (piPure W z) = 0 ∧ shift (piPure W z) = 0 :=
  ⟨q_packInitial _ (q_symmetric _) _ _,rfl,shift_packInitial _ _ _⟩

theorem normalP_pure (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hs : Continuous s) (hW : ContDiff ℝ ∞ W) (t : ℝ) :
    HasDerivAt (fun r : ℝ =>
      spatialIntegral (fun z => s z * H κ e μ (piVariation f (piPure W) r) z) t)
      (spatialIntegral (fun z => (normalP κ f z (s z) * q (W z)).trace) t) 0 := by
  simpa only [fun z => (piPure_components W z).1] using
    normalP_variation hk e μ hf hs (piPure_smooth hW) t

#print axioms normalP_expansion
#print axioms normalP_variation
#print axioms normalP_pure
end EMKG.Full.Geometry.Charged.Jets.ADM
