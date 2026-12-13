import InitialDataLift

/-! Identification of the integrated continuum Hamiltonian on a zero-shift
slice with the scalar constraint for the geometric initial data. -/
noncomputable section
namespace EMKG.Full.Geometry
open Physical Repair.Midpoint Repair.Midpoint.Gauge MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000

def normalMatterEnergy (e μ : ℝ) (f : Fields) (z : SpaceTime) :=
  let X := f.X z
  let B := fun i j => spatialD (f.A j) z i - spatialD (f.A i) z j
  let w := fun i => chargedD e (f.A i z) (f.φ z) (spatialD f.φ z i)
  ((∑ i, ∑ j, q X i j * f.E i z * f.E j z) + dot (f.p z) (f.p z)) / (2 * vol X^2) +
    (∑ i, ∑ j, ∑ k, ∑ l, inv X i k * inv X j l * B i j * B k l)/4 +
    ((∑ i, ∑ j, inv X i j * dot (w i) (w j)) + μ^2 * dot (f.φ z) (f.φ z))/2

def scalarConstraint (κ e μ : ℝ) (f : Fields) (k : Mat) (z : SpaceTime) :=
  let B := shape (f.X z) k
  spatialScalar f.X z + B.trace^2 - (B * B).trace - κ*normalMatterEnergy e μ f z

private theorem zero_shift_spatial (f : Fields) (hf : RegularFields f) (t : ℝ)
    (hs : ∀ x, shift (f.X (t,x)) = 0) (x : Spatial) (a i : Axis) :
    shift (spatialD f.X (t,x) a) i = 0 := by
  let z : SpaceTime := (t,x)
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj ⟨i.val + 7,by omega⟩
  have line : HasDerivAt (fun r : ℝ => z + r • direction a) (direction a) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (direction a)).const_add z
  have H := L.hasFDerivAt.comp_hasDerivAt 0
    ((hf.X.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp))
  have E : (fun r : ℝ => L (f.X (z + r • direction a))) = (fun _ => (0:ℝ)) := by
    funext r
    have loc : z + r • direction a = (t,x+r • Pi.single a 1) := by simp [z,direction]
    rw [loc]
    exact congrFun (hs _) i
  change HasDerivAt (fun r : ℝ => L (f.X (z + r • direction a))) _ 0 at H
  rw [E] at H
  exact H.unique (hasDerivAt_const _ _)

private theorem curvature_cont (κ : ℝ) (f : Fields) (hf : RegularFields f) :
    Continuous (fun z => curvature κ (f.X z) (spatialD f.X z)) := by
  have Y : ContDiff ℝ ∞ (fun z => spatialD f.X z) := contDiff_pi.mpr fun i =>
    field_derivative_smooth hf.X (direction i)
  have gr (z : SpaceTime) := gravity_contDiffAt κ hf.X.contDiffAt
    (contDiffAt_const (c := (0 : V))) (Y.contDiffAt (x := z))
    (contDiffAt_const (c := (0 : Axis → V))) (hf.det z) (hf.lapse z)
  have eq (X : V) (J : Axis → V) : gravity κ X 0 J 0 = curvature κ X J := by
    have qz (i j : Axis) : q 0 i j = 0 := by simp [q]
    have nz : N 0 = 0 := rfl
    have sz : shift 0 = 0 := rfl
    simp [gravity,kinetic,transport,driver,repair,L,tr,mix,qz,nz,sz]
  exact continuous_iff_continuousAt.mpr fun z => by simpa only [eq] using (gr z).continuousAt

/-- Smooth periodic data on the chosen slice may have arbitrary spatial
curvature, magnetic field, electric density, charged scalar and scalar momentum. -/
theorem hamiltonian_of_scalar_constraint (κ e μ t : ℝ) (hκ : κ ≠ 0) (f : Fields)
    (hf : RegularFields f) (hp : FieldPeriodic f.X) (k : Spatial → Mat)
    (hk : ∀ x, (k x).transpose = k x) (hP : ∀ x, f.P (t,x) = initialMomentum κ (f.X (t,x)) (k x))
    (hs : ∀ x, shift (f.X (t,x)) = 0)
    (hc : ∀ x, scalarConstraint κ e μ f (k x) (t,x) = 0) : continuumH κ e μ f t = 0 := by
  let C := fun z => curvature κ (f.X z) (spatialD f.X z)
  let B := fun z => N (f.X z) * vol (f.X z) * spatialScalar f.X z
  have split (x : Spatial) : continuumDensity κ e μ (fieldJet f (t,x)) - C (t,x) = B (t,x)/κ := by
    let z : SpaceTime := (t,x)
    have ⟨n,s,_,kp⟩ := data_legendre κ (f.X z) (k x) (hk x) hκ (hf.det z)
    rw [← hP x] at n s kp
    change N (f.P z) = 0 at n
    change shift (f.P z) = 0 at s
    change kinetic κ (f.X z) (f.P z) = _ at kp
    have sj (i j : Axis) : shift (spatialD f.X z i) j = 0 := zero_shift_spatial f hf t hs x i j
    have v : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
    have h := hc x
    change spatialScalar f.X z + _ - _ - κ * normalMatterEnergy e μ f z = 0 at h
    have r : spatialScalar f.X z = κ*normalMatterEnergy e μ f z +
        ((shape (f.X z) (k x) * shape (f.X z) (k x)).trace - (shape (f.X z) (k x)).trace^2) := by linarith
    have hz : shift (f.X z) = 0 := hs x
    change continuumDensity κ e μ (fieldJet f z) - curvature κ (f.X z) (spatialD f.X z) =
      N (f.X z) * vol (f.X z) * spatialScalar f.X z / κ
    simp only [continuumDensity,fieldJet,transport,driver,hz,kp,n,s,sj,
      Pi.zero_apply,zero_mul,mul_zero,add_zero,zero_add,Finset.sum_const_zero,r,normalMatterEnergy]
    field_simp
    ring
  have cont : Continuous (fun z => continuumDensity κ e μ (fieldJet f z)) :=
    continuous_iff_continuousAt.mpr fun z => (continuumDensity_smooth κ e μ f hf z).continuousAt.comp
      (fieldJet_continuous f hf).continuousAt
  have eq : spatialIntegral (fun z => continuumDensity κ e μ (fieldJet f z) - C z) t =
      spatialIntegral B t / κ := by
    unfold spatialIntegral
    rw [← integral_div]
    exact setIntegral_congr_fun measurableSet_Icc fun x _ => split x
  rw [spatialIntegral_sub cont (curvature_cont κ f hf)] at eq
  have neg := curvature_integral κ f.X hf.X hf.det hp t
  change spatialIntegral C t = -spatialIntegral B t / κ at neg
  change continuumH κ e μ f t - spatialIntegral C t = spatialIntegral B t / κ at eq
  rw [neg,neg_div] at eq
  linarith only [eq]

#print axioms hamiltonian_of_scalar_constraint
end EMKG.Full.Geometry
