import RateScalarVariationSmooth

/-! Pointwise integration by parts. The term in the derivative of the
smearing is expressed in precisely the convention of normalMatterPair. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def scalarBoundary (e : ℝ) (f : Fields) (s : Scalar) (u : SpaceTime → Plane)
    (i : Axis) (z : SpaceTime) :=
  s z * dot (normalScalarFlux e f i z) (u z)

def scalarPair (e μ : ℝ) (f : Fields) (s : Scalar) (u w : SpaceTime → Plane)
    (z : SpaceTime) :=
  dot (s z • normalScalarEuler e μ f z - vol (f.X z) • normalPhiTerm e f z (spatialD s z)) (u z) +
  dot ((s z / vol (f.X z)) • f.p z) (w z)

variable {f : Fields} {s : Scalar} {u w : SpaceTime → Plane}

theorem scalarBoundary_smooth (e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ u) (i : Axis) : ContDiff ℝ ∞ (scalarBoundary e f s u i) := by
  have B := normalScalarFlux_smooth e hf i
  exact hs.mul ((B.fst.mul hu.fst).add (B.snd.mul hu.snd))

theorem scalarBoundary_periodic (e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hs : FieldPeriodic s) (pu : FieldPeriodic u) (i : Axis) :
    FieldPeriodic (scalarBoundary e f s u i) := by
  intro t x y h
  have G (j) : spatialD f.φ (t,x) j = spatialD f.φ (t,y) j :=
    field_derivative_periodic hf.φ hp.φ (direction j) t x y h
  simp only [scalarBoundary,normalScalarFlux,normalGradient,hs t x y h,pu t x y h,
    hp.X t x y h,hp.A _ t x y h,hp.φ t x y h,G]

private theorem boundary_D (e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ u) (z : SpaceTime) (i : Axis) :
    spatialD (scalarBoundary e f s u i) z i =
      spatialD s z i * dot (normalScalarFlux e f i z) (u z) +
      s z * (dot (spatialD (normalScalarFlux e f i) z i) (u z) +
        dot (normalScalarFlux e f i z) (spatialD u z i)) := by
  have N := normalScalarFlux_smooth e hf i
  have A : HasDerivAt (fun r : ℝ => (normalScalarFlux e f i (z+r • direction i)).1)
      (spatialD (normalScalarFlux e f i) z i).1 0 :=
    (Gowdy.line_derivative N z (direction i)).fst
  have B : HasDerivAt (fun r : ℝ => (normalScalarFlux e f i (z+r • direction i)).2)
      (spatialD (normalScalarFlux e f i) z i).2 0 :=
    (Gowdy.line_derivative N z (direction i)).snd
  have U := Gowdy.line_derivative hu z (direction i)
  have S := Gowdy.line_derivative hs z (direction i)
  apply (Gowdy.line_derivative (scalarBoundary_smooth e hf hs hu i) z (direction i)).unique
  apply (S.fun_mul ((A.fun_mul U.fst).fun_add (B.fun_mul U.snd))).congr_deriv
  simp only [dot,spatialD,zero_smul,add_zero]
  ring

private theorem dot_add (a b p : Plane) : dot (a+b) p = dot a p + dot b p := by
  simp [dot]
  ring

private theorem dot_sub (a b p : Plane) : dot (a-b) p = dot a p - dot b p := by
  simp [dot]
  ring

private theorem dot_cov (A e : ℝ) (F u G : Plane) :
    dot F (chargedD e A u G) = dot ((e*A) • (F.2,-F.1)) u + dot F G := by
  simp [chargedD,dot]
  ring

theorem scalar_point_parts (e μ : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (hu : ContDiff ℝ ∞ u) (w : SpaceTime → Plane) (z : SpaceTime) :
    scalarWork e μ f s u w z =
      scalarPair e μ f s u w z + ∑ i, spatialD (scalarBoundary e f s u i) z i := by
  have M : vol (f.X z) • normalPhiTerm e f z (spatialD s z) =
      ∑ i, spatialD s z i • normalScalarFlux e f i z := by
    unfold normalPhiTerm normalScalarFlux
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  simp only [scalarWork,scalarPair,normalScalarEuler,M,boundary_D e hf hs hu,
    dot_cov,dot_add,dot_sub,scalar_dot_sum,scalar_dot_scale,mul_add,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,div_eq_mul_inv]
  ring

#print axioms scalar_point_parts
end EMKG.Full.Geometry.Charged.Jets.ADM
