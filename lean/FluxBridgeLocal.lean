import ScalarBridgeFlux
import RateVectorVariationLocal
import HomogeneousLaw

/-! Local vector variation of the full density. The ordered curl slots
are independent in this computation, including the diagonal. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}


namespace Maxwell

def variation (u w : Spatial) (b : Axis → Spatial) : OJet := (0,0,(u,w),0,b)

def speed (f : Fields) (i : Axis) (z : SpaceTime) :=
  lapse f z / volume f z * normalLowerE f z i + ∑ j, beta f j z * normalMagnetic f z j i

def flux (f : Fields) (i j : Axis) (z : SpaceTime) :=
  dens f z * normalRaisedMagnetic f z i j + beta f i z * f.E j z - beta f j z * f.E i z

def raw (e : ℝ) (f : Fields) (z : SpaceTime) (u w : Spatial) (b : Axis → Spatial) :=
  lapse f z *
    ((2 * ∑ i, normalLowerE f z i * w i) / (2 * volume f z) +
      volume f z / 4 * (2 * ∑ i, ∑ j, normalRaisedMagnetic f z i j * b i j) +
      volume f z / 2 * (2 * ∑ i, (e * (∑ j, inv (f.X z) i j *
        charge (normalGradient e f z j) (f.φ z))) * u i)) +
  ∑ i, beta f i z * ((∑ j, (w j * normalMagnetic f z i j + f.E j z * b i j)) +
    e * u i * charge (f.p z) (f.φ z))

private theorem affine (a b : ℝ) : HasDerivAt (fun r : ℝ => a + r * b) b 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a

private theorem magnetic_rate (f : Fields) (z : SpaceTime) (b : Axis → Spatial) :
    HasDerivAt (fun r : ℝ => ∑ i, ∑ j, ∑ k, ∑ l, inv (f.X z) i k * inv (f.X z) j l *
      (normalMagnetic f z i j + r * b i j) * (normalMagnetic f z k l + r * b k l))
      (2 * ∑ i, ∑ j, normalRaisedMagnetic f z i j * b i j) 0 := by
  let X := f.X z
  have I : ((q X)⁻¹).transpose = (q X)⁻¹ := by rw [Matrix.transpose_nonsing_inv,q_symmetric]
  have J (i j : Axis) : inv X j i = inv X i j := congrArg (fun M => M i j) I
  let Q (i j : Axis × Axis) := inv X i.1 j.1 * inv X i.2 j.2
  have H (i j : Axis × Axis) : Q j i = Q i j := by
    unfold Q
    rw [J i.1 j.1,J i.2 j.2]
  let B (i : Axis × Axis) := normalMagnetic f z i.1 i.2
  let C (i : Axis × Axis) := b i.1 i.2
  have D := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
      ((affine (B i) (C i)).const_mul (Q i j)).fun_mul (affine (B j) (C j))
  have L (i j : Axis × Axis) : Q i j * C i * (B j + 0*C j) + Q i j * (B i + 0*C i) * C j =
      Q i j * B j * C i + Q j i * B i * C j := by rw [H i j]; ring
  simp only [L,Finset.sum_add_distrib] at D
  rw [Finset.sum_comm (f:=fun i j => Q j i * B i * C j),← two_mul] at D
  simp only [Fintype.sum_prod_type,Q,B,C] at D
  apply D.congr_deriv
  simp only [normalRaisedMagnetic, Finset.mul_sum, Finset.sum_mul, mul_assoc,X]

private theorem transport_rate (e : ℝ) (f : Fields) (z : SpaceTime) (u w : Spatial)
    (b : Axis → Spatial) :
    HasDerivAt (fun r : ℝ => ∑ i, beta f i z *
      ((∑ j, (f.E j z + r * w j) * (normalMagnetic f z i j + r * b i j)) +
        dot (f.p z) (chargedD e (f.A i z + r * u i) (f.φ z) (spatialD f.φ z i))))
      (∑ i, beta f i z * ((∑ j, (w j * normalMagnetic f z i j + f.E j z * b i j)) +
        e * u i * charge (f.p z) (f.φ z))) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  have P : HasDerivAt (fun r : ℝ =>
      dot (f.p z) (chargedD e (f.A i z + r * u i) (f.φ z) (spatialD f.φ z i)))
      (e * u i * charge (f.p z) (f.φ z)) 0 := by
    convert affine (dot (f.p z) (normalGradient e f z i)) (e * u i * charge (f.p z) (f.φ z)) using 1
    funext r
    simp only [dot,chargedD,charge,normalGradient]
    ring
  have R := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ =>
    (affine (f.E j z) (w j)).fun_mul (affine (normalMagnetic f z i j) (b i j))
  simpa only [zero_mul,add_zero] using (R.fun_add P).const_mul (beta f i z)

theorem work (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) (u w : Spatial)
    (b : Axis → Spatial) :
    odot (continuumFlux κ e μ f z) (variation u w b) = raw e f z u w b := by
  have L := homogeneous_line_change _ _ (variation u w b)
    ((continuumDensity_smooth κ e μ f hf z).differentiableAt (by simp))
  let C := kinetic κ (f.X z) (f.P z) + curvature κ (f.X z) (spatialD f.X z) +
    transport (f.X z) (f.P z) (spatialD f.X z) + driver κ (f.X z) (f.P z) (spatialD f.X z)
  have E := (vector_electric_rate f (fun i _ => w i) z).add_const (dot (f.p z) (f.p z))
  have B := (magnetic_rate f z b).const_mul (volume f z / 4)
  have J := ((vector_current_rate e f (fun i _ => u i) 0 z).add_const
    (μ^2 * dot (f.φ z) (f.φ z))).const_mul (volume f z / 2)
  have N := (((E.div_const (2 * volume f z)).fun_add B).fun_add J).const_mul (lapse f z)
  have R := (N.fun_add (transport_rate e f z u w b)).const_add C
  simp only [continuumDensity,fieldJet,variation,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul] at L
  rw [continuumFlux,represent_pair]
  exact L.unique R

#print axioms work
end Maxwell
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
