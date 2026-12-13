import ConstraintBrackets

/-! Local normal-normal matter bracket for the smeared Euler gradient
forms. X,Y,U,A are arbitrary coefficients of the terms without smearing
derivatives. This calculation starts at those forms, independently of
the integration by parts needed to derive them. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

def normalMagnetic (f : Fields) (z : SpaceTime) (j k : Axis) :=
  spatialD (f.A k) z j - spatialD (f.A j) z k

def normalRaisedMagnetic (f : Fields) (z : SpaceTime) (i l : Axis) :=
  ∑ j, inv (f.X z) i j * ∑ k, inv (f.X z) l k * normalMagnetic f z j k

def normalLowerE (f : Fields) (z : SpaceTime) (l : Axis) :=
  ∑ k, q (f.X z) l k * f.E k z

def normalGradient (e : ℝ) (f : Fields) (z : SpaceTime) (j : Axis) :=
  chargedD e (f.A j z) (f.φ z) (spatialD f.φ z j)

def normalPhiTerm (e : ℝ) (f : Fields) (z : SpaceTime) (ds : Spatial) : Plane :=
  ∑ i, ds i • ∑ j, inv (f.X z) i j • normalGradient e f z j

/-- Configuration gradient with smear s paired against momentum gradient
with smear t. The metric pair allows arbitrary common ultralocal factors. -/
def normalMatterPair (e : ℝ) (f : Fields) (z : SpaceTime) (X Y : V)
    (U : Plane) (A : Spatial) (s t : ℝ) (ds : Spatial) : ℝ :=
  let v := vol (f.X z)
  ⟪s • X,t • Y⟫ +
  dot (s • U - v • normalPhiTerm e f z ds) ((t/v) • f.p z) +
  ∑ l, (s*A l - v*(∑ i, ds i * normalRaisedMagnetic f z i l)) * (t/v * normalLowerE f z l)

variable {f : Fields}

private theorem lower_contract (hf : RegularFields f) (z : SpaceTime) (k : Axis) :
    (∑ l, inv (f.X z) l k * normalLowerE f z l) = f.E k z := by
  let X := f.X z
  have I : ((q X)⁻¹).transpose = (q X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,q_symmetric]
  have H := Matrix.nonsing_inv_mul (q X) (isUnit_iff_ne_zero.mpr (hf.det z).ne')
  have C (j : Axis) : (∑ l, inv X l k*q X l j) = (1:Mat) k j := by
    change (((q X)⁻¹).transpose * q X) k j = _
    rw [I,H]
  simp only [normalLowerE,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,show f.X z = X from rfl,C]
  simp [Matrix.one_apply,ite_mul]

theorem magnetic_contract (hf : RegularFields f) (z : SpaceTime) (i : Axis) :
    (∑ l, normalRaisedMagnetic f z i l * normalLowerE f z l) =
      ∑ j, inv (f.X z) i j * ∑ k, f.E k z * normalMagnetic f z j k := by
  simp only [normalRaisedMagnetic,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← lower_contract hf z k,Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem dot_sum (F : Axis → Plane) (p : Plane) :
    dot (∑ i, F i) p = ∑ i, dot (F i) p := by
  simp [Fin.sum_univ_three,dot]
  ring

private theorem dot_scale (r : ℝ) (v p : Plane) : dot (r • v) p = r * dot v p := by
  simp [dot]
  ring

private theorem scalar_contract (e : ℝ) (f : Fields) (z : SpaceTime) (ds : Spatial) :
    dot (normalPhiTerm e f z ds) (f.p z) =
      ∑ i, ds i * ∑ j, inv (f.X z) i j * dot (f.p z) (normalGradient e f z j) := by
  have C (w : Plane) : dot w (f.p z) = dot (f.p z) w := by unfold dot; ring
  simp only [normalPhiTerm,dot_sum,dot_scale]
  exact Finset.sum_congr rfl fun i _ => congrArg (ds i * ·)
    (Finset.sum_congr rfl fun j _ => congrArg (inv (f.X z) i j * ·) (C _))

private theorem scalar_pair (s t v : ℝ) (hv : v ≠ 0) (U V p : Plane) :
    dot (s • U - v • V) ((t/v) • p) = s*t*(dot U p/v) - t*dot V p := by
  simp [dot]
  field_simp
  ring

private theorem split_pair (e : ℝ) (hf : RegularFields f) (z : SpaceTime) (X Y : V)
    (U : Plane) (A : Spatial) (s t : ℝ) (ds : Spatial) :
    let v := vol (f.X z)
    normalMatterPair e f z X Y U A s t ds =
      s*t*(⟪X,Y⟫ + dot U (f.p z)/v + ∑ l, A l * normalLowerE f z l/v) -
      t*(∑ i, ds i * ∑ j, inv (f.X z) i j * (v*matterMomentum e f j z)) := by
  intro v
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have K (l : Axis) : (s*A l - v*(∑ i, ds i * normalRaisedMagnetic f z i l)) *
      (t/v * normalLowerE f z l) =
      s*t*(A l * normalLowerE f z l/v) -
        t*(∑ i, ds i*(normalRaisedMagnetic f z i l*normalLowerE f z l)) := by
    simp only [← mul_assoc,← Finset.sum_mul]
    field_simp
  have E : (∑ l, (s*A l - v*(∑ i, ds i * normalRaisedMagnetic f z i l)) *
      (t/v * normalLowerE f z l)) = s*t*(∑ l, A l * normalLowerE f z l/v) -
        t*(∑ i, ds i * ∑ j, inv (f.X z) i j * ∑ k, f.E k z * normalMagnetic f z j k) := by
    simp only [K,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun l i => ds i * (normalRaisedMagnetic f z i l * normalLowerE f z l))]
    simp only [← Finset.mul_sum,magnetic_contract hf]
  have M (j : Axis) : v*matterMomentum e f j z =
      (∑ k, f.E k z * normalMagnetic f z j k) + dot (f.p z) (normalGradient e f z j) :=
    mul_div_cancel₀ _ hv
  dsimp only [normalMatterPair]
  rw [E,scalar_pair _ _ _ hv,scalar_contract,real_inner_smul_left,real_inner_smul_right]
  simp only [M,mul_add,Finset.sum_add_distrib]
  ring

theorem normal_matter_bracket (e : ℝ) (hf : RegularFields f) (z : SpaceTime)
    (X Y : V) (U : Plane) (A : Spatial) (s t : ℝ) (ds dt : Spatial) :
    normalMatterPair e f z X Y U A s t ds - normalMatterPair e f z X Y U A t s dt =
      ∑ i, (s*dt i-t*ds i) * ∑ j, inv (f.X z) i j * (vol (f.X z)*matterMomentum e f j z) := by
  rw [split_pair e hf,split_pair e hf]
  simp only [Finset.mul_sum,sub_mul,mul_assoc,Finset.sum_sub_distrib]
  ring

#print axioms magnetic_contract
#print axioms normal_matter_bracket
end EMKG.Full.Geometry.Charged.Jets.ADM
