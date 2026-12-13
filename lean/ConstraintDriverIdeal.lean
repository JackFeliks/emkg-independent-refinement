import ConstraintDriver

/-! The lapse equation's driver contribution belongs to the spatial
differential ideal of the four primary momenta. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

def driveFlux (f : Fields) (i : Axis) := fun z => driverY (f.X z) (f.P z) i
def driveSource (κ : ℝ) (f : Fields) :=
  fun z => driverN κ (f.X z) (f.P z) (spatialD f.X z)
def driveCorrection (κ : ℝ) (f : Fields) :=
  fun z => (∑ i, dx (driveFlux f i) i z) - driveSource κ f z

variable {f : Fields}

private theorem drive_sum {v : Axis → Scalar} (h : ∀ i, Driver f (v i)) :
    Driver f (fun z => ∑ i, v i z) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private theorem drive_regular (hf : RegularFields f) {v : Scalar} (h : Driver f v) :
    ContDiff ℝ ∞ v := by
  induction h with
  | zero => exact contDiff_const
  | normal => exact πN_smooth hf
  | tangential i => exact πB_smooth hf i
  | add _ _ u v => exact u.add v
  | mul h _ v => exact h.mul v
  | spatial i _ v => exact smooth_dx v i

theorem driveFlux_driver (hf : RegularFields f) (i : Axis) : Driver f (driveFlux f i) := by
  have K (j : Axis) : ContDiff ℝ ∞ (fun z => -N (f.X z) * inv (f.X z) j i) :=
    (lapse_smooth hf).neg.mul
      (contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) j i)
  exact (Driver.mul (beta_smooth hf i) Driver.normal).add
    (drive_sum (v:=fun j z => (-N (f.X z) * inv (f.X z) j i) * πB f j z)
      (fun j => Driver.mul (K j) (Driver.tangential j)))

theorem driveFlux_smooth (hf : RegularFields f) (i : Axis) : ContDiff ℝ ∞ (driveFlux f i) :=
  drive_regular hf (driveFlux_driver hf i)

private theorem coefficients (κ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (fun z => driverNN κ (f.X z) (f.P z)) ∧
    ∀ i, ContDiff ℝ ∞ (fun z => driverNB κ (f.X z) (f.P z) (spatialD f.X z) i) := by
  have Q (i j : Axis) : ContDiff ℝ ∞ (fun z => q (f.X z) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.X.contDiffAt i j
  have P (i j : Axis) : ContDiff ℝ ∞ (fun z => q (f.P z) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.P.contDiffAt i j
  have I (i j : Axis) : ContDiff ℝ ∞ (fun z => inv (f.X z) i j) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j
  have Y (a i j : Axis) : ContDiff ℝ ∞ (fun z => q (spatialD f.X z a) i j) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q (smooth_dx hf.X a).contDiffAt i j
  have D (a : Axis) : ContDiff ℝ ∞ (fun z => N (spatialD f.X z a)) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_N (smooth_dx hf.X a).contDiffAt
  have G (a i j : Axis) : ContDiff ℝ ∞ (fun z => gamma (f.X z) (spatialD f.X z) a i j) := by
    unfold gamma
    fun_prop
  have trP : ContDiff ℝ ∞ (fun z => tr (f.X z) (f.P z)) := by
    unfold tr mix
    fun_prop
  have v (z : SpaceTime) : 0 < vol (f.X z) := Real.sqrt_pos.mpr (hf.det z)
  have V₀ := volume_smooth hf
  have N₀ := lapse_smooth hf
  have A := πN_smooth hf
  have B := πB_smooth hf
  unfold volume at V₀
  unfold lapse at N₀
  unfold πN at A
  unfold πB at B
  unfold driverNN driverNB
  constructor
  · fun_prop (disch := intro z; have := v z; positivity)
  · intro i
    fun_prop (disch := intro z; have := v z; positivity)

theorem driveSource_driver (κ : ℝ) (hf : RegularFields f) : Driver f (driveSource κ f) := by
  obtain ⟨A,B⟩ := coefficients κ hf
  exact (Driver.mul A Driver.normal).add
    (drive_sum (v:=fun i z => driverNB κ (f.X z) (f.P z) (spatialD f.X z) i * πB f i z)
      (fun i => Driver.mul (B i) (Driver.tangential i)))

theorem driveCorrection_driver (κ : ℝ) (hf : RegularFields f) :
    Driver f (driveCorrection κ f) := by
  have A := drive_sum (v:=fun i => dx (driveFlux f i) i)
    (fun i => Driver.spatial i (driveFlux_driver hf i))
  have B := Driver.mul (contDiff_const (c:=(-1:ℝ))) (driveSource_driver κ hf)
  unfold driveCorrection
  simpa only [neg_one_mul,sub_eq_add_neg] using A.add B

#print axioms driveFlux_smooth
#print axioms driveCorrection_driver
end EMKG.Full.Geometry.Charged.Jets.ADM
