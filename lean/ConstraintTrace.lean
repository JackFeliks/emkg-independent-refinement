import ConstraintBase

/-! Initial ADM constraints depend only on the canonical trace. In particular
the time derivatives of a development need not equal those of a data extension. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

private theorem connection_smooth {f : Fields} (hf : RegularFields f) (k i j : Axis) :
    ContDiff ℝ ∞ (spatialLeviCivita f.X k i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hInv := cd_inv hf.X.contDiffAt (hf.det z)
  have hdq (a b c : Axis) := cd_q
    ((field_derivative_smooth hf.X (direction a)).contDiffAt (x := z)) b c
  simp_rw [funext (spatialLeviCivita_eq_gamma f.X hf.X k i j)]
  unfold gamma spatialD
  fun_prop

theorem connection_trace {f b : Fields} (hf : RegularFields f) (hb : RegularFields b)
    (eq : SliceEq f b) (k i j : Axis) (x : Spatial) :
    spatialLeviCivita f.X k i j (0,x) = spatialLeviCivita b.X k i j (0,x) := by
  have X (y : Spatial) : f.X (0,y) = b.X (0,y) := congrArg (fun u => u.1.1) (eq y)
  rw [spatialLeviCivita_eq_gamma _ hf.X,spatialLeviCivita_eq_gamma _ hb.X,
    X x,funext (spatial_trace hf.X hb.X X x)]

theorem curvature_trace {f b : Fields} (hf : RegularFields f) (hb : RegularFields b)
    (eq : SliceEq f b) (x : Spatial) :
    spatialScalar f.X (0,x) = spatialScalar b.X (0,x) := by
  have X : f.X (0,x) = b.X (0,x) := congrArg (fun u => u.1.1) (eq x)
  have G := connection_trace hf hb eq
  have D (k i j : Axis) := spatial_trace (connection_smooth hf k i j)
    (connection_smooth hb k i j) (G k i j) x
  simp only [spatialScalar,spatialRicci,ricciProduct,D,G,X]

private theorem matrix_product_smooth {A B : SpaceTime → Mat}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j))
    (hB : ∀ i j, ContDiff ℝ ∞ (fun z => B z i j)) (i j : Axis) :
    ContDiff ℝ ∞ (fun z => (A z * B z) i j) := by
  simpa only [Matrix.mul_apply] using
    (ContDiff.sum (s := Finset.univ) fun m _ => (hA i m).mul (hB m j))

private theorem matrix_trace_smooth {A : SpaceTime → Mat}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) :
    ContDiff ℝ ∞ (fun z => (A z).trace) := by
  simpa only [Matrix.trace,Matrix.diag_apply] using
    (ContDiff.sum (s := Finset.univ) fun m _ => hA m m)

theorem admK_smooth (κ : ℝ) {f : Fields} (hf : RegularFields f) (i j : Axis) :
    ContDiff ℝ ∞ (fun z => admK κ f z i j) := by
  have hX (i j : Axis) : ContDiff ℝ ∞ (fun z => q (f.X z) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.X.contDiffAt i j
  have hP (i j : Axis) : ContDiff ℝ ∞ (fun z => q (f.P z) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.P.contDiffAt i j
  have hV : ContDiff ℝ ∞ (fun z => vol (f.X z)) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_vol hf.X.contDiffAt (hf.det z)
  have hN (z : SpaceTime) : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have hB := matrix_product_smooth hX hP
  exact (contDiff_const.div hV hN).mul ((matrix_product_smooth hB hX i j).sub
    (((matrix_trace_smooth hB).div_const 2).mul (hX i j)))

private def mixed (κ : ℝ) (f : Fields) (z : SpaceTime) : Mat :=
  let B := (q (f.X z))⁻¹ * admK κ f z
  B - B.trace • (1 : Mat)

private theorem mixed_smooth (κ : ℝ) {f : Fields} (hf : RegularFields f) (i j : Axis) :
    ContDiff ℝ ∞ (fun z => mixed κ f z i j) := by
  have hi (i j : Axis) : ContDiff ℝ ∞ (fun z => (q (f.X z))⁻¹ i j) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j
  have hB := matrix_product_smooth hi (admK_smooth κ hf)
  exact (hB i j).sub ((matrix_trace_smooth hB).mul contDiff_const)

theorem admK_trace (κ : ℝ) {f b : Fields} (eq : SliceEq f b) (x : Spatial) :
    admK κ f (0,x) = admK κ b (0,x) := by
  have X : f.X (0,x) = b.X (0,x) := congrArg (fun u => u.1.1) (eq x)
  have P : f.P (0,x) = b.P (0,x) := congrArg (fun u => u.1.2) (eq x)
  simp only [admK,X,P]

theorem vacuum_trace (κ : ℝ) {f b : Fields} (hf : RegularFields f) (hb : RegularFields b)
    (eq : SliceEq f b) (j : Axis) (x : Spatial) :
    GaugeExample.vacuumMomentum f.X (admK κ f) j (0,x) =
    GaugeExample.vacuumMomentum b.X (admK κ b) j (0,x) := by
  have X (y : Spatial) : f.X (0,y) = b.X (0,y) := congrArg (fun u => u.1.1) (eq y)
  have M (y : Spatial) : mixed κ f (0,y) = mixed κ b (0,y) := by
    simp only [mixed,X,admK_trace κ eq]
  have D (i : Axis) := spatial_trace (mixed_smooth κ hf i j) (mixed_smooth κ hb i j)
    (fun y => congrArg (fun L : Mat => L i j) (M y)) x i
  simp only [mixed] at D
  simp only [GaugeExample.vacuumMomentum,D,connection_trace hf hb eq,X,admK_trace κ eq]

theorem gravity_trace (κ e μ : ℝ) {f b : Fields} (hf : RegularFields f) (hb : RegularFields b)
    (eq : SliceEq f b) (x : Spatial) :
    hamC κ e μ f (0,x) = hamC κ e μ b (0,x) ∧
    (∀ j, momC κ e f j (0,x) = momC κ e b j (0,x)) ∧
    (primaryZero f (0,x) ↔ primaryZero b (0,x)) := by
  have X : f.X (0,x) = b.X (0,x) := congrArg (fun u => u.1.1) (eq x)
  have P : f.P (0,x) = b.P (0,x) := congrArg (fun u => u.1.2) (eq x)
  obtain ⟨_,E,_,M⟩ := matter_trace e μ hf hb eq x
  refine ⟨?_,fun j => ?_,?_⟩
  · simp only [hamC,scalarConstraint,curvature_trace hf hb eq,admK_trace κ eq,X,E]
  · rw [momC,momC,vacuum_trace κ hf hb eq,M]
  · rw [primaryZero,primaryZero,P]

/-- The extension carrying the data can have arbitrary time dependence as long
as its momenta come from the specified second form everywhere. Only its initial
slice must agree with the development, and only there do we use the constraints. -/
theorem gravity_initial_of_data {κ e μ : ℝ} {f b : Fields} (hk : κ ≠ 0)
    (hf : RegularFields f) (hb : RegularFields b) (eq : SliceEq f b) (k : SpaceTime → Mat)
    (hs : ∀ z, (k z).transpose = k z) (hp : ∀ z, b.P z = initialMomentum κ (b.X z) (k z))
    (x : Spatial) (hc : scalarConstraint κ e μ b (k (0,x)) (0,x) = 0)
    (hm : ∀ j, GaugeExample.vacuumMomentum b.X k j (0,x) = κ/2*matterMomentum e b j (0,x)) :
    gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x) := by
  have K : admK κ b = k :=
    funext fun z => admK_of_initial κ b z _ hk (hb.det z) (hs z) (hp z)
  obtain ⟨H,M,P⟩ := gravity_trace κ e μ hf hb eq x
  refine ⟨⟨?_,fun j => ?_⟩,P.mpr ?_⟩
  · rw [H,hamC,K,hc]
  · rw [M,momC,K,hm,sub_self]
  · simp [primaryZero,hp,initialMomentum]

theorem spatial_gravity_initial (d : SpatialData) {κ e μ : ℝ} {f : Fields}
    (hk : κ ≠ 0) (_he : e ≠ 0) (hf : RegularFields f) (eq : SliceEq f (d.fields κ e μ))
    (x : Spatial) : gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x) := by
  refine gravity_initial_of_data hk hf (d.regular κ e μ) eq (d.secondForm κ e μ)
    (fun _ => Matrix.diagonal_transpose _) (fun _ => rfl) x (d.scalar_constraint κ e μ _) ?_
  intro j
  rw [d.momentum_constraint,d.matter_momentum,mul_zero]

theorem magnetic_gravity_initial (d : MagneticData) {κ e μ : ℝ} {f : Fields}
    (hk : κ ≠ 0) (he : e ≠ 0) (hf : RegularFields f) (eq : SliceEq f (d.fields κ e μ))
    (x : Spatial) : gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x) :=
  gravity_initial_of_data hk hf (d.regular κ e μ) eq (d.secondForm κ e μ)
    (d.symmetric κ e μ) (fun _ => rfl) x (d.scalar_constraint κ e μ _)
    (fun j => d.momentum_constraint κ e μ he j _)

#print axioms gravity_trace
#print axioms gravity_initial_of_data
#print axioms spatial_gravity_initial
#print axioms magnetic_gravity_initial
end EMKG.Full.Geometry.Charged.Jets
