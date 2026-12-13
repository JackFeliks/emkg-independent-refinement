import HyperTransportBound

/-! Initial gradient compatibility is preserved on the full supplied slab.
The proof uses periodic integration and the exact transport identity. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


variable {v : SpaceTime → State} {T : ℝ}

namespace YTransport

def energy (v : SpaceTime → State) (z : SpaceTime) := form (error v z)
def current (v : SpaceTime → State) (j : Axis) (z : SpaceTime) :=
  speedB v j z * energy v z

theorem smoothEnergy (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (energy v) :=
  ContDiff.sum (s:=univ) fun i _ => (smoothE hv i).inner (𝕜:=ℝ) (smoothE hv i)

theorem energyTest (hv : ContDiff ℝ ∞ v) (pv : FieldPeriodic v) : ADM.Test (energy v) := by
  refine ADM.test (smoothEnergy hv) ?_
  have X : FieldPeriodic (fieldX v) := fun t x y h =>
    congrArg (fun s : State => s.1.1) (pv t x y h)
  intro t x y h
  have E : error v (t,x) = error v (t,y) := by
    funext i
    exact congrArg₂ (· - ·) (congrArg (projY i) (pv t x y h))
      (field_derivative_periodic (smoothX hv) X (direction i) t x y h)
  exact congrArg form E

theorem currentTest (hv : ContDiff ℝ ∞ v) (pv : FieldPeriodic v) (j : Axis) :
    ADM.Test (current v j) := by
  refine ADM.test ((smoothB hv j).mul (smoothEnergy hv)) ?_
  intro t x y h
  exact congrArg₂ (· * ·) (congrArg (fun s : State => shift s.1.1 j) (pv t x y h))
    ((energyTest hv pv).periodic trivial t x y h)

theorem energyD (hv : ContDiff ℝ ∞ v) (z w : SpaceTime) :
    fderiv ℝ (energy v) z w = ∑ i, 2 * ⟪err v i z, fderiv ℝ (err v i) z w⟫ := by
  apply (Gowdy.line_derivative (smoothEnergy hv) z w).unique
  unfold energy form error
  apply HasDerivAt.fun_sum
  intro i _
  have E := Gowdy.line_derivative (smoothE hv i) z w
  apply (E.inner ℝ E).congr_deriv
  simp only [zero_smul,add_zero,real_inner_comm,two_mul]

theorem balance (hk : κ ≠ 0) (hv : ContDiff ℝ ∞ v)
    (hq : ∀ z, (q (v z).1.1).PosDef) (hn : ∀ z, 0 < N (v z).1.1)
    (R : RawSystem κ e μ T v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Spatial) :
    dt (energy v) (t,x) - (∑ j, dx (current v j) j (t,x)) =
    rate κ v (t,x) (error v (t,x)) := by
  let z := (t,x)
  have D : dt (energy v) (t,x) = ∑ i, 2 * ⟪err v i (t,x), dt (err v i) (t,x)⟫ :=
    energyD hv (t,x) timeAxis
  have F (j : Axis) : dx (current v j) j (t,x) =
      dx (speedB v j) j (t,x) * energy v (t,x) +
      speedB v j (t,x) * ∑ i, 2 * ⟪err v i (t,x), dx (err v i) j (t,x)⟫ :=
    (ADM.product_dx (smoothB hv j) (smoothEnergy hv) j z).trans
      (congrArg (_ + ·) (congrArg (_ * ·) (energyD hv z (direction j))))
  simp only [D,F,transport hk hv hq hn R ht,inner_add_right,inner_sum,real_inner_smul_right,
    mul_add,Finset.mul_sum,sum_add_distrib]
  rw [sum_comm (f:=fun i j => 2 * (speedB v j (t,x) * ⟪err v i (t,x),dx (err v i) j (t,x)⟫))]
  simp only [mul_left_comm (2:ℝ) (speedB v _ _),rate,error,energy]
  abel

theorem ok_iff (hv : ContDiff ℝ ∞ v) (z : SpaceTime) :
    YOk v z ↔ energy v z = 0 := by
  have E : YOk v z ↔ error v z = 0 := by
    simp only [YOk,funext_iff,error,Pi.zero_apply,err,fieldY,gradX hv,sub_eq_zero]
  rw [E]
  exact ⟨fun h => by simp [energy,h,form],fun h => form_zero h⟩

end YTransport

open YTransport in
theorem recover_Y (hk : κ ≠ 0) (hv : ContDiff ℝ ∞ v) (pv : FieldPeriodic v)
    (hq : ∀ z, (q (v z).1.1).PosDef) (hn : ∀ z, 0 < N (v z).1.1)
    (H : RawSystem κ e μ T v) (init : ∀ x, YOk v (0,x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, YOk v (t,x) := by
  obtain ⟨C,_,B⟩ := YTransport.rate_bound κ T hv (fun z => (hq z).det_pos) hn
  have Z := ADM.WaveEnergy.periodic_zero (T:=T) (energyTest hv pv) (currentTest hv pv) (C:=C)
    (fun t ht x hx => (YTransport.balance hk hv hq hn H ht x).trans_le (B t ht x hx _))
    (fun x => (ok_iff hv (0,x)).mp (init x)) (fun _ _ _ => form_nn _)
  exact fun t ht x => (ok_iff hv (t,x)).mpr (Z t ht x)

#print axioms recover_Y
end EMKG.Full.Geometry.Charged.Jets.Hyper
