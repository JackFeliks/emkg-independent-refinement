import GaugeBareNormal

/-! The exact arbitrary-shift decomposition of the canonical Hamiltonian.
All metric, scalar and electromagnetic components are retained. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open MeasureTheory ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
variable {κ : ℝ} {f : Fields}

def shiftCurrent (f : Fields) (i : Axis) : Scalar :=
  fun z => 2 * ∑ j, beta f j z * piMixed f z i j

theorem shiftCurrent_test (hf : RegularFields f) (hp : PeriodicFields f) (i : Axis) :
    Test (shiftCurrent f i) := by
  have P (j : Axis) : Test (fun z => piMixed f z i j) :=
    test (piMixed_smooth hf i j) (fun t x y h => by
      simp only [piMixed,hp.P t x y h,hp.X t x y h])
  exact (Linked.const 2).mul (Linked.sum fun j => (beta_test hf hp j).mul (P j))

theorem shiftCurrent_dx (hf : RegularFields f) (i : Axis) (z : SpaceTime) :
    dx (shiftCurrent f i) i z =
      2 * ∑ j, (shift (spatialD f.X z i) j * piMixed f z i j +
        beta f j z * dx (fun w => piMixed f w i j) i z) := by
  have H (j : Axis) := (beta_smooth hf j).mul (piMixed_smooth hf i j)
  have C : ContDiff ℝ ∞ (shiftCurrent f i) :=
    contDiff_const.mul (ContDiff.sum (s:=univ) fun j _ => H j)
  apply (Gowdy.line_derivative C z (direction i)).unique
  apply ((HasDerivAt.fun_sum (u:=univ)
    (fun j _ => Gowdy.line_derivative (H j) z (direction i))).const_mul 2).congr_deriv
  apply congrArg (2*·)
  apply sum_congr rfl
  intro j _
  change dx (fun w => beta f j w * piMixed f w i j) i z = _
  rw [product_dx (beta_smooth hf j) (piMixed_smooth hf i j),Planar.shift_spatial hf.X]
  rfl

theorem transport_split (X P : V) (Y : Axis → V) :
    transport X P Y =
      (∑ k, shift X k * ∑ i, ∑ j, q P i j * q (Y k) i j) +
      2 * ∑ i, ∑ k, shift (Y i) k * (q P*q X) i k := by
  have D : (∑ i, ∑ j, ∑ k, q P i j * (shift X k * q (Y k) i j)) =
      ∑ k, shift X k * ∑ i, ∑ j, q P i j * q (Y k) i j := by
    simp only [mul_sum]
    rw [sum_comm (f:=fun k i => ∑ j, shift X k * (q P i j * q (Y k) i j))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  have E : (∑ i, ∑ j, ∑ k, q P i j * (q X k j * shift (Y i) k)) =
      ∑ i, ∑ k, shift (Y i) k * (q P*q X) i k := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [Matrix.mul_apply,mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [show q X k j = q X j k from congrFun (congrFun (q_symmetric X) j) k]
    ring
  have F : (∑ i, ∑ j, ∑ k, q P i j * (q X i k * shift (Y j) k)) =
      ∑ i, ∑ j, ∑ k, q P i j * (q X k j * shift (Y i) k) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [show q P j i = q P i j from congrFun (congrFun (q_symmetric P) i) j,
      show q X j k = q X k j from congrFun (congrFun (q_symmetric X) k) j]
  simp only [transport,mul_add,sum_add_distrib,F,E,D]
  ring

theorem shift_density (hk : κ ≠ 0) (e : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    transport (f.X z) (f.P z) (spatialD f.X z) +
      (∑ i, beta f i z * (vol (f.X z)*matterMomentum e f i z)) =
    (∑ i, beta f i z * M κ e f i z) + ∑ i, dx (shiftCurrent f i) i z := by
  have E (i : Axis) :
      M κ e f i z =
      (∑ a, ∑ b, q (f.P z) a b * q (spatialD f.X z i) a b) -
        2*(∑ a, dx (fun y => piMixed f y a i) a z) +
        vol (f.X z)*matterMomentum e f i z := by
    simp only [M,momC,volume,dx,piMixed]
    field_simp
    linear_combination -(vacuum_momentum_divergence κ hf i z)
  have C : (∑ a, ∑ i, beta f i z * dx (fun w => piMixed f w a i) a z) =
      ∑ i, beta f i z * ∑ a, dx (fun w => piMixed f w a i) a z := by
    rw [sum_comm]
    simp only [mul_sum]
  rw [transport_split]
  simp only [shiftCurrent_dx hf,E,sum_add_distrib,← mul_sum,C]
  have J (i : Axis) : shift (f.X z) i = beta f i z := rfl
  simp only [J,piMixed,mul_add,mul_sub,mul_left_comm (beta _ _ _) (2:ℝ),
    sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

def gaugeDensity (κ : ℝ) (f : Fields) : Scalar :=
  fun z => driver κ (f.X z) (f.P z) (spatialD f.X z)

def admDensity (κ e μ : ℝ) (f : Fields) : Scalar :=
  fun z => lapse f z * H κ e μ f z + ∑ i, beta f i z * M κ e f i z

theorem admDensity_test (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    Test (admDensity κ e μ f) :=
  ((lapse_test hf hp).mul (H_test κ e μ hf hp)).add
    (Linked.sum fun i => (beta_test hf hp i).mul (M_test κ e hf hp i))

theorem gaugeDensity_zero (κ : ℝ) {z : SpaceTime} (h : primaryZero f z) :
    gaugeDensity κ f z = 0 := by
  simp only [gaugeDensity,driver,h.1,h.2,zero_mul,sum_const_zero,add_zero]

theorem density_split (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    continuumDensity κ e μ (fieldJet f z) =
      admDensity κ e μ f z + gaugeDensity κ f z + (∑ i, dx (shiftCurrent f i) i z) +
        (curvature κ (f.X z) (spatialD f.X z) +
         N (f.X z) * vol (f.X z) * spatialScalar f.X z / κ) := by
  have V : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  simp only [admDensity,gaugeDensity,← normal_density κ e μ hk hf]
  have rearr (a b c d : ℝ) : a+b+c+d = a+(b+d)+c := by ring
  rw [rearr _ _ (driver _ _ _ _) (∑ i, _),← shift_density hk e hf z]
  simp only [continuumDensity,fieldJet,kinetic_factor,normalMatterEnergy,lapse,beta,matterMomentum,
    mul_div_cancel₀ _ V]
  field_simp
  ring

private theorem curvature_continuous (κ : ℝ) (hf : RegularFields f) :
    Continuous (fun z => curvature κ (f.X z) (spatialD f.X z)) := by
  have Y : ContDiff ℝ ∞ (fun z => spatialD f.X z) := smooth_spatial hf.X
  have gr (z : SpaceTime) := gravity_contDiffAt κ hf.X.contDiffAt
    (contDiffAt_const (c := (0 : V))) (Y.contDiffAt (x := z))
    (contDiffAt_const (c := (0 : Axis → V))) (hf.det z) (hf.lapse z)
  have eq (X : V) (J : Axis → V) : gravity κ X 0 J 0 = curvature κ X J := by
    have qz (i j : Axis) : q 0 i j = 0 := by simp [q]
    have nz : N 0 = 0 := rfl
    have sz : shift 0 = 0 := rfl
    simp [gravity,kinetic,transport,driver,repair,L,tr,mix,qz,nz,sz]
  exact continuous_iff_continuousAt.mpr fun z => by simpa only [eq] using (gr z).continuousAt

theorem full_integrated (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (t : ℝ) :
    continuumH κ e μ f t = spatialIntegral (fun z =>
      lapse f z * H κ e μ f z + (∑ i, beta f i z * M κ e f i z) +
        driver κ (f.X z) (f.P z) (spatialD f.X z)) t := by
  let L := fun z => continuumDensity κ e μ (fieldJet f z)
  let A := fun z => admDensity κ e μ f z + gaugeDensity κ f z
  let B := fun z => N (f.X z) * vol (f.X z) * spatialScalar f.X z
  let J := fun z => ∑ i, dx (shiftCurrent f i) i z
  let R := fun z => curvature κ (f.X z) (spatialD f.X z)
  have E : A = fun z => (L z - J z) - (R z + B z / κ) := by
    funext z
    unfold A L R J B
    rw [density_split hk e μ hf]
    ring
  have Lc : Continuous L := continuous_iff_continuousAt.mpr fun z =>
    (continuumDensity_smooth κ e μ f hf z).continuousAt.comp (fieldJet_continuous f hf).continuousAt
  have Rc : ContDiff ℝ ∞ (spatialScalar f.X) := contDiff_iff_contDiffAt.mpr fun _ =>
    spatialScalar_reg (by simp) hf (field_smooth hf).contDiffAt
  have Bc : Continuous B := (((lapse_smooth hf).mul (volume_smooth hf)).mul Rc).continuous
  have C := shiftCurrent_test hf hp
  have Jc : Continuous J := continuous_finsetSum _ fun i _ =>
    (smooth_dx (C i).left i).continuous
  have Jz : spatialIntegral J t = 0 := spatialIntegral_divergence (shiftCurrent f)
    (fun i => (C i).left) (fun i => (C i).periodic trivial) t
  have Rz : spatialIntegral R t = -spatialIntegral B t / κ :=
    curvature_integral κ f.X hf.X hf.det hp.X t
  have Rc' : Continuous R := curvature_continuous κ hf
  change spatialIntegral L t = spatialIntegral A t
  have F : Continuous (fun z => R z + B z / κ) := Rc'.add (Bc.div_const κ)
  have G : Continuous (fun z => L z - J z) := Lc.sub Jc
  rw [E,spatialIntegral_sub G F,spatialIntegral_sub Lc Jc,
    spatialIntegral_add Rc' (Bc.div_const κ),Jz,Rz,neg_div,
    show spatialIntegral (fun z => B z / κ) t = spatialIntegral B t / κ by
      unfold spatialIntegral; rw [integral_div]]
  ring

theorem bare_integrated (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (h : ∀ z, primaryZero f z) (t : ℝ) :
    continuumH κ e μ f t =
      spatialIntegral (fun z => lapse f z * H κ e μ f z + ∑ i, beta f i z * M κ e f i z) t := by
  rw [full_integrated hk e μ hf hp]
  exact congrArg (fun u => spatialIntegral u t) (funext fun z =>
    add_eq_left.mpr (gaugeDensity_zero κ (h z)))

#print axioms full_integrated
#print axioms bare_integrated

end EMKG.Full.Geometry.Charged.Jets.ADM
