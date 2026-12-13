import ConstraintBase

/-! Regularity of the geometric constraints as functions of the actual
fields. One pointwise argument covers smooth and analytic regularity. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {n : ℕ∞ω} {f : Fields} {z : SpaceTime}

private theorem regD {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : SpaceTime → W} (hn : n+1 ≤ n) (hu : ContDiffAt ℝ n u z) (i : Axis) :
    ContDiffAt ℝ n (fun p => spatialD u p i) z :=
  (hu.fderiv_right hn).clm_apply contDiffAt_const

private theorem regDot {u v : SpaceTime → Plane} (hu : ContDiffAt ℝ n u z)
    (hv : ContDiffAt ℝ n v z) :
    ContDiffAt ℝ n (fun p => dot (u p) (v p)) z :=
  (hu.fst.mul hv.fst).add (hu.snd.mul hv.snd)

private theorem regCharged (e : ℝ) (hn : n+1 ≤ n)
    (h : ContDiffAt ℝ n (fieldValue f) z) (i : Axis) :
    ContDiffAt ℝ n (fun p => chargedD e (f.A i p) (f.φ p) (spatialD f.φ p i)) z := by
  have E : ContDiffAt ℝ n (fun _ : SpaceTime => e) z := contDiffAt_const
  have A : ContDiffAt ℝ n (f.A i) z := contDiffAt_pi.mp h.snd.fst.fst i
  have F : ContDiffAt ℝ n f.φ z := h.snd.fst.snd
  have U := regD hn F i
  exact (U.fst.sub ((E.mul A).mul F.snd)).prodMk (U.snd.add ((E.mul A).mul F.fst))

theorem normalEnergy_reg (e μ : ℝ) (hn : n+1 ≤ n)
    (hf : RegularFields f) (h : ContDiffAt ℝ n (fieldValue f) z) :
    ContDiffAt ℝ n (normalMatterEnergy e μ f) z := by
  have X : ContDiffAt ℝ n f.X z := h.fst.fst
  have A (i : Axis) : ContDiffAt ℝ n (f.A i) z := contDiffAt_pi.mp h.snd.fst.fst i
  have E (i : Axis) : ContDiffAt ℝ n (f.E i) z := contDiffAt_pi.mp h.snd.snd.fst i
  have F : ContDiffAt ℝ n f.φ z := h.snd.fst.snd
  have P : ContDiffAt ℝ n f.p z := h.snd.snd.snd
  have B (i j : Axis) := (regD hn (A j) i).sub (regD hn (A i) j)
  have I := cd_inv X (hf.det z)
  have V := cd_vol X (hf.det z)
  have Q : 0 < vol (f.X z) := Real.sqrt_pos.mpr (hf.det z)
  unfold normalMatterEnergy
  dsimp only
  refine ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_
  · refine ContDiffAt.div (ContDiffAt.add ?_ (regDot P P))
      (contDiffAt_const.mul (V.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ Q.ne'))
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((cd_q X i j).mul (E i)).mul (E j)
  · apply ContDiffAt.div_const
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
        (((I i k).mul (I j l)).mul (B i j)).mul (B k l)
  · apply ContDiffAt.div_const
    refine ContDiffAt.add ?_ (contDiffAt_const.mul (regDot F F))
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (I i j).mul (regDot (regCharged e hn h i) (regCharged e hn h j))

theorem matterMomentum_reg (e : ℝ) (j : Axis) (hn : n+1 ≤ n)
    (hf : RegularFields f) (h : ContDiffAt ℝ n (fieldValue f) z) :
    ContDiffAt ℝ n (matterMomentum e f j) z := by
  have X : ContDiffAt ℝ n f.X z := h.fst.fst
  have A (i : Axis) : ContDiffAt ℝ n (f.A i) z := contDiffAt_pi.mp h.snd.fst.fst i
  have E (i : Axis) : ContDiffAt ℝ n (f.E i) z := contDiffAt_pi.mp h.snd.snd.fst i
  have P : ContDiffAt ℝ n f.p z := h.snd.snd.snd
  unfold matterMomentum
  refine ContDiffAt.div (ContDiffAt.add ?_ (regDot P (regCharged e hn h j)))
    (cd_vol X (hf.det z)) (Real.sqrt_pos.mpr (hf.det z)).ne'
  exact ContDiffAt.sum fun i _ => (E i).mul ((regD hn (A i) j).sub (regD hn (A j) i))

theorem connection_reg (hn : n+1 ≤ n) (hf : RegularFields f)
    (h : ContDiffAt ℝ n (fieldValue f) z) (k i j : Axis) :
    ContDiffAt ℝ n (spatialLeviCivita f.X k i j) z := by
  have X : ContDiffAt ℝ n f.X z := h.fst.fst
  have D (a b c : Axis) := regD hn (cd_q X a b) c
  unfold spatialLeviCivita
  apply ContDiffAt.div_const
  exact ContDiffAt.sum fun a _ => (cd_inv X (hf.det z) k a).mul
    (((D j a i).add (D i a j)).sub (D i j a))

theorem spatialScalar_reg (hn : n+1 ≤ n) (hf : RegularFields f)
    (h : ContDiffAt ℝ n (fieldValue f) z) :
    ContDiffAt ℝ n (spatialScalar f.X) z := by
  have X : ContDiffAt ℝ n f.X z := h.fst.fst
  have G := connection_reg hn hf h
  have R (i j : Axis) : ContDiffAt ℝ n (spatialRicci (spatialLeviCivita f.X) i j) z := by
    unfold spatialRicci ricciProduct
    refine ContDiffAt.sum fun k _ =>
      ((regD hn (G k i j) k).sub (regD hn (G k i k) j)).add ?_
    exact ContDiffAt.sum fun l _ =>
      ((G k k l).mul (G l i j)).sub ((G k j l).mul (G l i k))
  unfold spatialScalar
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (cd_inv X (hf.det z) i j).mul (R i j)

private theorem matrix_product_reg {A B : SpaceTime → Mat}
    (hA : ∀ i j, ContDiffAt ℝ n (fun p => A p i j) z)
    (hB : ∀ i j, ContDiffAt ℝ n (fun p => B p i j) z) (i j : Axis) :
    ContDiffAt ℝ n (fun p => (A p * B p) i j) z := by
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hA i k).mul (hB k j)

private theorem trace_reg {A : SpaceTime → Mat}
    (hA : ∀ i j, ContDiffAt ℝ n (fun p => A p i j) z) :
    ContDiffAt ℝ n (fun p => (A p).trace) z := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact ContDiffAt.sum fun k _ => hA k k

private theorem invMatrix_reg (hf : RegularFields f)
    (h : ContDiffAt ℝ n (fieldValue f) z) (i j : Axis) :
    ContDiffAt ℝ n (fun p => (q (f.X p))⁻¹ i j) z :=
  cd_inv (show ContDiffAt ℝ n f.X z from h.fst.fst) (hf.det z) i j

theorem admK_reg (κ : ℝ) (hf : RegularFields f)
    (h : ContDiffAt ℝ n (fieldValue f) z) (i j : Axis) :
    ContDiffAt ℝ n (fun p => admK κ f p i j) z := by
  have X : ContDiffAt ℝ n f.X z := h.fst.fst
  have P : ContDiffAt ℝ n f.P z := h.fst.snd
  have B := matrix_product_reg (A:=fun p => q (f.X p)) (B:=fun p => q (f.P p))
    (cd_q X) (cd_q P)
  have C := matrix_product_reg (B:=fun p => q (f.X p)) B (cd_q X)
  have v := cd_vol X (hf.det z)
  have Q : 0 < vol (f.X z) := Real.sqrt_pos.mpr (hf.det z)
  simp only [admK,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  exact ((contDiffAt_const (c:=κ)).div v Q.ne').mul
    ((C i j).sub (((trace_reg B).div_const 2).mul (cd_q X i j)))

theorem hamC_reg (κ e μ : ℝ) (hn : n+1 ≤ n) (hf : RegularFields f)
    (h : ContDiffAt ℝ n (fieldValue f) z) : ContDiffAt ℝ n (hamC κ e μ f) z := by
  have B := matrix_product_reg (A:=admK κ f) (B:=fun p => (q (f.X p))⁻¹)
    (admK_reg κ hf h) (invMatrix_reg hf h)
  have C := matrix_product_reg B B
  exact (((spatialScalar_reg hn hf h).add ((trace_reg B).pow 2)).sub (trace_reg C)).sub
    ((contDiffAt_const (c:=κ)).mul (normalEnergy_reg e μ hn hf h))

theorem vacuumMomentum_reg (κ : ℝ) (j : Axis) (hn : n+1 ≤ n) (hf : RegularFields f)
    (h : ContDiffAt ℝ n (fieldValue f) z) :
    ContDiffAt ℝ n (GaugeExample.vacuumMomentum f.X (admK κ f) j) z := by
  let B := fun p => (q (f.X p))⁻¹ * admK κ f p
  let L := fun p => B p - (B p).trace • (1 : Mat)
  have H (a b : Axis) : ContDiffAt ℝ n (fun p => B p a b) z :=
    matrix_product_reg (A:=fun p => (q (f.X p))⁻¹) (B:=admK κ f)
      (invMatrix_reg hf h) (admK_reg κ hf h) a b
  have R (a b : Axis) : ContDiffAt ℝ n (fun p => L p a b) z := by
    simp only [L,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact (H a b).sub ((trace_reg (A:=B) H).mul contDiffAt_const)
  have G := connection_reg hn hf h
  unfold GaugeExample.vacuumMomentum
  dsimp only
  refine ContDiffAt.sum fun a _ => (regD hn (R a j) a).add ?_
  exact ContDiffAt.sum fun b _ =>
    ((G a a b).mul (R b j)).sub ((G b a j).mul (R a b))

theorem momC_reg (κ e : ℝ) (j : Axis) (hn : n+1 ≤ n) (hf : RegularFields f)
    (h : ContDiffAt ℝ n (fieldValue f) z) : ContDiffAt ℝ n (momC κ e f j) z :=
  (vacuumMomentum_reg κ j hn hf h).sub
    ((contDiffAt_const (c:=κ/2)).mul (matterMomentum_reg e j hn hf h))

theorem hamC_analytic (κ e μ : ℝ) (hf : RegularFields f)
    (ha : AnalyticAt ℝ (fieldValue f) z) : AnalyticAt ℝ (hamC κ e μ f) z :=
  (hamC_reg (n:=ω) κ e μ (by simp) hf ha.contDiffAt).analyticAt

theorem momC_analytic (κ e : ℝ) (j : Axis) (hf : RegularFields f)
    (ha : AnalyticAt ℝ (fieldValue f) z) : AnalyticAt ℝ (momC κ e f j) z :=
  (momC_reg (n:=ω) κ e j (by simp) hf ha.contDiffAt).analyticAt

theorem hamC_smooth (κ e μ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (hamC κ e μ f) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    hamC_reg κ e μ (by simp) hf (field_smooth hf).contDiffAt

theorem momC_smooth (κ e : ℝ) (j : Axis) (hf : RegularFields f) :
    ContDiff ℝ ∞ (momC κ e f j) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    momC_reg κ e j (by simp) hf (field_smooth hf).contDiffAt

#print axioms hamC_analytic
#print axioms momC_analytic
#print axioms hamC_smooth
#print axioms momC_smooth
end EMKG.Full.Geometry.Charged.Jets
