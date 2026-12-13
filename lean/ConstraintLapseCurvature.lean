import ConstraintBrackets

/-! Lapse variation of the first-order curvature density. The momentum
flux divergence is retained pointwise for an arbitrary spatial metric. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def lapseV : V := packInitial ((0:Mat),1,0)

def curveN (κ : ℝ) (X : V) (Y : Axis → V) : ℝ :=
  curvature κ (X+lapseV) Y - curvature κ X Y

def curveY (κ : ℝ) (X : V) (Y : Axis → V) (i : Axis) : ℝ :=
  curvature κ X (Y+Pi.single i lapseV) - curvature κ X Y

theorem q_lapseV : q lapseV = 0 := q_packInitial 0 (by simp) _ _
theorem N_lapseV : N lapseV = 1 := rfl
theorem shift_lapseV : shift lapseV = 0 := shift_packInitial _ _ _

theorem q_add_lapseV (X : V) (r : ℝ) : q (X + r • lapseV) = q X := by
  have E (W : V) : q (X+r • W) = q X + r • q W := by
    ext i j
    simp [q,add_div,mul_div_assoc]
  rw [E,q_lapseV,smul_zero,add_zero]

theorem N_add_lapseV (X : V) (r : ℝ) : N (X + r • lapseV) = N X + r := by
  change N X + r * N lapseV = N X + r
  rw [N_lapseV,mul_one]

private def piece (X : V) (Y : Axis → V) (i j k : Axis) : ℝ :=
  gamma X Y k i j * Physical.K X Y k i j - gamma X Y k i k * Physical.K X Y j i j -
    N X * vol X * inv X i j * ∑ l,
      (gamma X Y k k l * gamma X Y l i j - gamma X Y k j l * gamma X Y l i k)

private theorem pieces (κ : ℝ) (X : V) (Y : Axis → V) :
    curvature κ X Y = (∑ i, ∑ j, ∑ k, piece X Y i j k) / κ := by
  simp only [curvature,piece,sum_sub_distrib,mul_sum,mul_sub]

theorem curvature_lapseN (κ : ℝ) (X : V) (Y : Axis → V) (r : ℝ) :
    curvature κ (X + r • lapseV) Y = curvature κ X Y + r * curveN κ X Y := by
  have q1 : q (X+lapseV) = q X := by simpa using q_add_lapseV X 1
  have n1 : N (X+lapseV) = N X + 1 := by simpa using N_add_lapseV X 1
  simp only [curveN,pieces,← sub_div,← mul_div_assoc,← add_div,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib]
  apply congrArg (· / κ)
  repeat' apply sum_congr rfl <;> intro _ _
  simp only [piece,gamma,Physical.K,vol,inv,q_add_lapseV,N_add_lapseV,q1,n1]
  ring

private def yPiece (X : V) (Y : Axis → V) (a i j k : Axis) : ℝ :=
  (if a=k then vol X * inv X i j * gamma X Y k i j else 0) -
  (if a=j then vol X * inv X i j * gamma X Y k i k else 0)

private theorem yVariation (κ : ℝ) (X : V) (Y : Axis → V) (a : Axis) (r : ℝ) :
    curvature κ X (Y + r • (Pi.single a lapseV : Axis → V)) =
      curvature κ X Y + r * ((∑ i, ∑ j, ∑ k, yPiece X Y a i j k) / κ) := by
  have Q (m : Axis) : q ((Y + r • (Pi.single a lapseV : Axis → V)) m) = q (Y m) := by
    by_cases h : a=m
    · subst m
      simpa only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same] using q_add_lapseV (Y a) r
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  have L (m : Axis) : N ((Y + r • (Pi.single a lapseV : Axis → V)) m) = N (Y m) + (if a=m then r else 0) := by
    by_cases h : a=m
    · subst m
      simpa only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,if_true] using N_add_lapseV (Y a) r
    · simp [h]
  simp only [pieces,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  apply congrArg (· / κ)
  repeat' apply sum_congr rfl <;> intro _ _
  simp only [piece,yPiece,gamma,Physical.K,Q,L]
  split_ifs <;> ring

private theorem curveY_eq (κ : ℝ) (X : V) (Y : Axis → V) (a : Axis) :
    curveY κ X Y a = (∑ i, ∑ j, ∑ k, yPiece X Y a i j k) / κ := by
  have H := yVariation κ X Y a 1
  rw [one_smul,one_mul] at H
  rw [curveY,H,add_sub_cancel_left]

theorem curvature_lapseY (κ : ℝ) (X : V) (Y : Axis → V) (i : Axis) (r : ℝ) :
    curvature κ X (Y + r • (Pi.single i lapseV : Axis → V)) = curvature κ X Y + r * curveY κ X Y i := by
  rw [curveY_eq,yVariation]

variable {f : Fields}

/-- Contravariant spatial metric density with lapse replaced by one. -/
def unitWeight (f : Fields) : WeightField := fun i j z => vol (f.X z) * inv (f.X z) i j

theorem unitWeight_smooth (hf : RegularFields f) (i j : Axis) :
    ContDiff ℝ ∞ (unitWeight f i j) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (cd_vol hf.X.contDiffAt (hf.det z)).mul (cd_inv hf.X.contDiffAt (hf.det z) i j)

private theorem levi_smooth (hf : RegularFields f) (k i j : Axis) :
    ContDiff ℝ ∞ (spatialLeviCivita f.X k i j) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    connection_reg (by simp) hf (field_smooth hf).contDiffAt k i j

theorem curveN_firstOrder (κ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    curveN κ (f.X z) (spatialD f.X z) =
      firstOrderRicci (unitWeight f) (spatialLeviCivita f.X) z / κ := by
  let U := fun p => f.X p + lapseV
  have qU (p) : q (U p) = q (f.X p) := by simpa [U] using q_add_lapseV (f.X p) 1
  have nU (p) : N (U p) = N (f.X p) + 1 := by simpa [U] using N_add_lapseV (f.X p) 1
  have hU : ContDiff ℝ ∞ U := hf.X.add contDiff_const
  have hd (p) : 0 < (q (U p)).det := by rw [qU]; exact hf.det p
  have du : spatialD U z = spatialD f.X z := by
    funext a
    exact (Gowdy.line_derivative hU z (direction a)).unique
      ((Gowdy.line_derivative hf.X z (direction a)).add_const lapseV)
  have gu : spatialLeviCivita U = spatialLeviCivita f.X := by
    funext k i j p
    simp only [spatialLeviCivita,inv,qU]
  let W : WeightField := fun i j p => weight (f.X p) i j
  have hW (i j) : ContDiff ℝ ∞ (W i j) := contDiff_iff_contDiffAt.mpr fun p =>
    ((cd_N hf.X.contDiffAt).mul (cd_vol hf.X.contDiffAt (hf.det p))).mul
      (cd_inv hf.X.contDiffAt (hf.det p) i j)
  have wu (i j : Axis) : (fun p => weight (U p) i j) =
      fun p => W i j p + unitWeight f i j p := by
    funext p
    simp only [W,unitWeight,weight,nU,vol,inv,qU]
    ring
  have dw (i j a : Axis) : spatialD (fun p => W i j p + unitWeight f i j p) z a =
      spatialD (W i j) z a + spatialD (unitWeight f i j) z a :=
    (Gowdy.line_derivative ((hW i j).add (unitWeight_smooth hf i j)) z (direction a)).unique
      ((Gowdy.line_derivative (hW i j) z (direction a)).fun_add
        (Gowdy.line_derivative (unitWeight_smooth hf i j) z (direction a)))
  have E := curvature_eq_firstOrder κ U hU hd z
  rw [du,gu] at E
  change curvature κ (U z) (spatialD f.X z) - curvature κ (f.X z) (spatialD f.X z) = _
  rw [E,curvature_eq_firstOrder κ f.X hf.X hf.det z,← sub_div]
  apply congrArg (· / κ)
  simp only [firstOrderRicci,← sum_sub_distrib]
  repeat' apply sum_congr rfl <;> intro i hi
  simp only [wu,dw,congrFun (wu _ _) z,W]
  ring

private theorem div_sum (F : Axis → Axis → Scalar)
    (h : ∀ i a, ContDiff ℝ ∞ (F i a)) (z : SpaceTime) :
    (∑ a, spatialD (fun p => ∑ i, F i a p) z a) =
      ∑ i, ∑ a, spatialD (F i a) z a := by
  rw [sum_comm (f:=fun i a => spatialD (F i a) z a)]
  refine sum_congr rfl fun a _ => ?_
  exact (Gowdy.line_derivative (ContDiff.sum (s:=univ) fun i _ => h i a) z (direction a)).unique
    (HasDerivAt.fun_sum (u:=univ) fun i _ => Gowdy.line_derivative (h i a) z (direction a))

private theorem div_slot (u v : Scalar) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (k j : Axis) (z : SpaceTime) :
    (∑ a, spatialD (fun p => (if a=k then u p else 0) - (if a=j then v p else 0)) z a) =
      spatialD u z k - spatialD v z j := by
  have E (a : Axis) :
      spatialD (fun p => (if a=k then u p else 0) - (if a=j then v p else 0)) z a =
      (if a=k then spatialD u z a else 0) - (if a=j then spatialD v z a else 0) := by
    by_cases h : a=k <;> by_cases g : a=j
    · simp only [if_pos h,if_pos g]
      exact (Gowdy.line_derivative (hu.sub hv) z (direction a)).unique
        ((Gowdy.line_derivative hu z (direction a)).fun_sub
          (Gowdy.line_derivative hv z (direction a)))
    · simp only [if_pos h,if_neg g,sub_zero]
    · simp only [if_neg h,if_pos g,zero_sub]
      exact (Gowdy.line_derivative hv.neg z (direction a)).unique
        (Gowdy.line_derivative hv z (direction a)).neg
    · simp [if_neg h,if_neg g,spatialD]
  simp only [E,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]

/-- Exactly the divergence converting the first-order curvature density
back to the Ricci scalar. No integration over space is performed. -/
theorem curveY_divergence (κ : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    (∑ a, spatialD (fun p => curveY κ (f.X p) (spatialD f.X p) a) z a) =
      ricciBoundary (unitWeight f) (spatialLeviCivita f.X) z / κ := by
  let W := unitWeight f
  let G := spatialLeviCivita f.X
  let F : Axis → Axis → Axis → Axis → Scalar := fun i j k a p =>
    (if a=k then W i j p * G k i j p else 0) - (if a=j then W i j p * G k i k p else 0)
  have hF (i j k a : Axis) : ContDiff ℝ ∞ (F i j k a) := by
    unfold F
    apply ContDiff.sub
    · by_cases h : a=k
      · simp only [if_pos h]
        exact (unitWeight_smooth hf i j).mul (levi_smooth hf k i j)
      · simp only [if_neg h]
        exact contDiff_const
    · by_cases h : a=j
      · simp only [if_pos h]
        exact (unitWeight_smooth hf i j).mul (levi_smooth hf k i k)
      · simp only [if_neg h]
        exact contDiff_const
  have E (a : Axis) : (fun p => curveY κ (f.X p) (spatialD f.X p) a) =
      fun p => (∑ i, ∑ j, ∑ k, F i j k a p) / κ := by
    funext p
    simp only [curveY_eq,yPiece,F,W,G,unitWeight,spatialLeviCivita_eq_gamma f.X hf.X]
  have hi (i j a : Axis) : ContDiff ℝ ∞ (fun p => ∑ k, F i j k a p) :=
    ContDiff.sum fun k _ => hF i j k a
  have hj (i a : Axis) : ContDiff ℝ ∞ (fun p => ∑ j, ∑ k, F i j k a p) :=
    ContDiff.sum fun j _ => hi i j a
  have hd (a : Axis) : spatialD (fun p => (∑ i, ∑ j, ∑ k, F i j k a p) / κ) z a =
      spatialD (fun p => ∑ i, ∑ j, ∑ k, F i j k a p) z a / κ := by
    have hu := ContDiff.sum (s:=univ) fun i _ => hj i a
    exact (Gowdy.line_derivative (hu.div_const κ) z (direction a)).unique
      ((Gowdy.line_derivative hu z (direction a)).div_const κ)
  simp only [E,hd,← sum_div]
  apply congrArg (· / κ)
  rw [div_sum _ hj z]
  unfold ricciBoundary
  refine sum_congr rfl fun i _ => ?_
  rw [div_sum _ (hi i) z]
  refine sum_congr rfl fun j _ => ?_
  rw [div_sum _ (hF i j) z]
  refine sum_congr rfl fun k _ => ?_
  exact div_slot _ _ ((unitWeight_smooth hf i j).mul (levi_smooth hf k i j))
    ((unitWeight_smooth hf i j).mul (levi_smooth hf k i k)) k j z

theorem lapse_curvature (κ : ℝ) {f : Fields} (hf : RegularFields f) (z : SpaceTime) :
    curveN κ (f.X z) (spatialD f.X z) -
      (∑ i, spatialD (fun p => curveY κ (f.X p) (spatialD f.X p) i) z i) =
      -(vol (f.X z) * spatialScalar f.X z) / κ := by
  have E : weightedRicci (unitWeight f) (spatialLeviCivita f.X) z =
      vol (f.X z) * spatialScalar f.X z := by
    simp only [weightedRicci,unitWeight,spatialScalar,mul_sum,mul_assoc]
  rw [curveN_firstOrder κ hf,curveY_divergence κ hf,← sub_div,
    ← ricci_plus_firstOrder _ _ (unitWeight_smooth hf) (levi_smooth hf),E]
  ring

#print axioms curvature_lapseN
#print axioms curvature_lapseY
#print axioms lapse_curvature

end EMKG.Full.Geometry.Charged.Jets.ADM
