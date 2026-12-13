import GaugeCovVolume

/-! The mixed spatial momentum has density weight one and a matrix
commutator term. Taking traces removes the commutator. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Cov
open Set Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

abbrev SM (A : SpaceTime → Mat) := ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)

variable {A C : SpaceTime → Mat}

theorem smul_matrix (ha : SM A) (hc : SM C) : SM (fun z => A z*C z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (s:=Finset.univ) fun k _ => (ha i k).mul (hc k j)

theorem strace (ha : SM A) : ContDiff ℝ ∞ (fun z => (A z).trace) :=
  ContDiff.sum (s:=Finset.univ) fun k _ => ha k k

theorem md_matrix (ha : SM A) (hc : SM C) (m : Axis) (s : Scalar) (z : SpaceTime) :
    matrixD m s (fun w => A w*C w) z =
      matrixD m s A z * C z + A z * matrixD m s C z := by
  ext i j
  simp only [matrixD,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [msum (fun k w => A w i k*C w k j) (fun k => (ha i k).mul (hc k j)),
    ← sum_add_distrib]
  exact sum_congr rfl fun k _ => mmul (ha i k) (hc k j) m s z

theorem md_trace (ha : SM A) (m : Axis) (s : Scalar) (z : SpaceTime) :
    md m s (fun w => (A w).trace) z = (matrixD m s A z).trace :=
  msum (fun k w => A w k k) (fun k => ha k k) m s z

theorem ps (hf : RegularFields f) : SM (fun z => q (f.P z)) :=
  fun i j => contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.P.contDiffAt i j

theorem pi_matrix (e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (x : Spatial) :
    let z := (t,x)
    matrixD m s (fun p => q (f.P p)) z =
      dx s m z • q (f.P z) - (B m s z).transpose*q (f.P z) - q (f.P z)*B m s z := by
  intro z
  have E : dt f.P z = packInitial (liePiMatrix f m s z,0,0) :=
    congrArg (fun u : CanonicalPoint => u.1.2) (h x)
  ext i j
  simp only [matrixD,Matrix.of_apply,md,Planar.metric_dt hf.P,E]
  rw [q_packInitial _ (liePi_symmetric _ _ _ _)]
  simp only [liePiMatrix,Matrix.of_apply,liePi,product_dx hs (ps hf i j),
    B,Matrix.transpose_apply,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,δ]
  by_cases hi : i=m <;> by_cases hj : j=m <;>
    simp [hi,hj,mul_comm] <;> ring

def mixed (f : Fields) : SpaceTime → Mat := fun z => q (f.X z) * q (f.P z)

theorem ms (hf : RegularFields f) : SM (mixed f) := smul_matrix (gs hf) (ps hf)

theorem mixed_rate (e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (x : Spatial) :
    let z := (t,x)
    matrixD m s (mixed f) z = dx s m z • mixed f z +
      B m s z * mixed f z - mixed f z * B m s z := by
  dsimp only
  unfold mixed
  rw [md_matrix (A:=fun z => q (f.X z)) (gs hf) (ps hf),metric_matrix hf (metric_from_lie e hf h),
    pi_matrix e hf hs h]
  simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_assoc]
  abel

theorem mixed_trace (e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (x : Spatial) :
    let z := (t,x)
    md m s (fun p => (mixed f p).trace) z = dx s m z * (mixed f z).trace := by
  dsimp only
  rw [md_trace (ms hf),mixed_rate e hf hs h,Matrix.trace_sub,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul,Matrix.trace_mul_comm (B m s _)]
  ring

theorem mixed_square (e : ℝ) (hf : RegularFields f) (hs : ContDiff ℝ ∞ s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (x : Spatial) :
    let z := (t,x)
    md m s (fun p => (mixed f p * mixed f p).trace) z =
      2*dx s m z * (mixed f z*mixed f z).trace := by
  dsimp only
  rw [md_trace (smul_matrix (ms hf) (ms hf)),md_matrix (ms hf) (ms hf),
    Matrix.trace_add,Matrix.trace_mul_comm (mixed f _),mixed_rate e hf hs h]
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm (mixed f _ * B m s _),← Matrix.mul_assoc (mixed f _),
    Matrix.trace_mul_comm (mixed f _ * mixed f _),← Matrix.mul_assoc]
  ring

#print axioms mixed_rate
#print axioms mixed_square
end EMKG.Full.Geometry.Charged.Jets.ADM.Cov
