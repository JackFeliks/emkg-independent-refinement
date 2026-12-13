import GaugeBareMatterBase

/-! Regularity of the local test integrands for constant matter probes. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
variable {κ : ℝ} {f : Fields} {s t : Scalar}

theorem scalar_probe_test (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (u w : Plane) :
    Test (scalarPair e μ f s (fun _ => u) (fun _ => w)) := by
  have V : ContDiff ℝ ∞ (fun z => vol (f.X z)) := volume_smooth hf
  have I (i j) : ContDiff ℝ ∞ (fun z => inv (f.X z) i j) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j
  have G (i) : ContDiff ℝ ∞ (fun z => normalGradient e f z i) :=
    scalar_gradient_smooth e hf hf.φ i
  have B : ContDiff ℝ ∞ (fun z => normalPhiTerm e f z (spatialD s z)) :=
    ContDiff.sum (s:=univ) fun i _ => (S.spatial i).left.smul
      (ContDiff.sum (s:=univ) fun j _ => (I i j).smul (G j))
  have F := normalScalarFlux_smooth e hf
  have E : ContDiff ℝ ∞ (normalScalarEuler e μ f) :=
    (((contDiff_const (c:=μ^2)).mul V).smul hf.φ).add
      (ContDiff.sum (s:=univ) fun i _ =>
        (((contDiff_const (c:=e)).mul (hf.A i)).smul
          ((F i).snd.prodMk (F i).fst.neg)).sub (smooth_dx (F i) i))
  have Y := (S.left.smul E).sub (V.smul B)
  have Z := (S.left.div V (fun z => (Real.sqrt_pos.mpr (hf.det z)).ne')).smul hf.p
  apply test
  · exact ((Y.fst.mul (contDiff_const (c:=u.1))).add (Y.snd.mul (contDiff_const (c:=u.2)))).add
      ((Z.fst.mul (contDiff_const (c:=w.1))).add (Z.snd.mul (contDiff_const (c:=w.2))))
  have P (i) : FieldPeriodic (fun z => normalGradient e f z i) := by
    intro r x y h
    have d : spatialD f.φ (r,x) i = spatialD f.φ (r,y) i :=
      field_derivative_periodic hf.φ hp.φ (direction i) r x y h
    simp only [normalGradient,hp.A _ r x y h,hp.φ r x y h,d]
  have Q (i) : FieldPeriodic (normalScalarFlux e f i) := by
    intro r x y h
    simp only [normalScalarFlux,hp.X r x y h,fun j => P j r x y h]
  intro r x y h
  have d (i) : spatialD (normalScalarFlux e f i) (r,x) i =
      spatialD (normalScalarFlux e f i) (r,y) i :=
    field_derivative_periodic (F i) (Q i) (direction i) r x y h
  have a (i) : spatialD s (r,x) i = spatialD s (r,y) i := (S.spatial i).periodic trivial r x y h
  simp only [scalarPair,normalScalarEuler,normalPhiTerm,d,a,S.periodic trivial r x y h,
    fun j => P j r x y h,fun j => Q j r x y h,hp.A _ r x y h,hp.X r x y h,
    hp.p r x y h,hp.φ r x y h]

theorem vector_probe_test (e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (u w : Spatial) :
    Test (vectorWork e f s (fun i _ => u i) (fun i _ => w i)) := by
  apply test (vector_work_smooth e hf hp S (fun i => Linked.const (u i))
    (fun i => contDiff_const (c:=w i)))
  intro r x y h
  have G (i) : normalGradient e f (r,x) i = normalGradient e f (r,y) i := by
    have d : spatialD f.φ (r,x) i = spatialD f.φ (r,y) i :=
      field_derivative_periodic hf.φ hp.φ (direction i) r x y h
    simp only [normalGradient,hp.A _ r x y h,hp.φ r x y h,d]
  have d (i l) := ((vector_flux_test hf hp i l).spatial i).periodic trivial r x y h
  have a (i) : spatialD s (r,x) i = spatialD s (r,y) i := (S.spatial i).periodic trivial r x y h
  have v : volume f (r,x) = volume f (r,y) := congrArg vol (hp.X r x y h)
  simp only [vectorWork,vectorCoeff,normalLowerE,dx,d,a,v,S.periodic trivial r x y h,G,
    fun i j => (normal_raised_test hf hp i j).periodic trivial r x y h,
    hp.φ r x y h,hp.X r x y h,hp.E _ r x y h]

theorem scalar_omega_test (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (u w : Plane) : Test (fun z => scalarOmega (flow κ e μ f z) u w) := by
  have C := (flow_smooth κ e μ hf).snd
  have F := C.fst.snd
  have G := C.snd.snd
  apply test
  · exact ((F.fst.mul (contDiff_const (c:=w.1))).add (F.snd.mul (contDiff_const (c:=w.2)))).sub
      ((G.fst.mul (contDiff_const (c:=u.1))).add (G.snd.mul (contDiff_const (c:=u.2))))
  intro r x y h
  exact congrArg (fun a => scalarOmega a u w)
    (euler_periodic (continuumFlux_smooth κ e μ f hf) (continuumFlux_periodic κ e μ f hf hp)
      r x y h)

theorem vector_omega_test (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (u w : Spatial) : Test (fun z => vectorOmega (flow κ e μ f z) u w) := by
  have C := (flow_smooth κ e μ hf).snd
  apply test
  · exact (ContDiff.sum (s:=univ) fun i _ => (contDiff_pi.mp C.fst.fst i).mul
      (contDiff_const (c:=w i))).sub (ContDiff.sum (s:=univ) fun i _ =>
        (contDiff_pi.mp C.snd.fst i).mul (contDiff_const (c:=u i)))
  intro r x y h
  exact congrArg (fun a => vectorOmega a u w)
    (euler_periodic (continuumFlux_smooth κ e μ f hf) (continuumFlux_periodic κ e μ f hf hp)
      r x y h)

#print axioms vector_probe_test
#print axioms scalar_probe_test
end EMKG.Full.Geometry.Charged.Jets.ADM
