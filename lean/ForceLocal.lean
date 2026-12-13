import ForceWork
/-! Localization of the full spatial momentum rate, including the
lapse Hessian and all three Lie derivatives for the moving coordinates. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical Set Filter ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}
variable {W U : SpaceTime → V} {t : ℝ}

theorem hess_sym (hf : RegularFields f) {s : Scalar} (S : Test s) (z : SpaceTime) :
    (hess f s z).transpose = hess f s z := by
  ext i j
  change spatialHess f s j i z = spatialHess f s i j z
  have H (k) := levi_comm hf.X k j i z
  have D : spatialD (fun p => spatialD s p i) z j =
      spatialD (fun p => spatialD s p j) z i := congrFun (Cov.comm S.left i j) z
  simp only [spatialHess,D,H]

theorem normal_sym (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) (z : SpaceTime) :
    (normalEuler κ e μ f z).transpose = normalEuler κ e μ f z := by
  have J : ((q (f.X z))⁻¹).transpose = (q (f.X z))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,q_symmetric]
  simp only [normalEuler,normalQ,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.transpose_mul,q_symmetric,J,hess_sym hf (lapse_test hf hp),Matrix.mul_assoc]

theorem normal_test (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) (i j : Axis) :
    Test (fun z => normalEuler κ e μ f z i j) := by
  have S := lapse_test hf hp
  have V : Test (volume f) := test (volume_smooth hf)
    (fun t x y r => congrArg vol (hp.X t x y r))
  have A := metric_entry_test (metricEuler_smooth κ e μ hf (Linked.const 1))
    (metricEuler_periodic κ e μ hf hp (Linked.const 1)) i j
  have B (a b) : Test (fun z => hess f (lapse f) z a b) :=
    ((S.spatial b).spatial a).sub (Linked.sum fun k =>
      (levi_metric_test hf hp k a b).mul (S.spatial k))
  have Y := inv_metric_test hf hp
  have L := waveCovLap_test hf hp S
  simp only [normalEuler,normalQ,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  refine (S.mul A).add ((V.div_const κ).mul ((L.mul (Y i j)).sub ?_))
  simp only [Matrix.mul_apply]
  exact Linked.sum fun k => (Linked.sum fun l => (Y i l).mul (B l k)).mul (Y k j)

theorem shift_test (hf : RegularFields f) (hp : PeriodicFields f) (a i j : Axis) :
    Test (fun z => liePiMatrix f a (beta f a) z i j) := by
  have S := beta_test hf hp a
  have D := lieLift_periodic hf hp a S
  have h : ContDiff ℝ ∞ (lieLift f a (beta f a)).P := (lieLift_smooth hf a S).fst.snd
  have p : FieldPeriodic (lieLift f a (beta f a)).P := fun t x y hxy =>
    congrArg (fun v => v.1.2) (D t x y hxy)
  have Y := metric_entry_test h p i j
  simp only [lieLift_P] at Y
  exact Y

theorem trace_unit (A : Mat) (h : A.transpose = A) (i j : Axis) (s : ℝ) :
    (A * q (s • packInitial (Matrix.single i j (1:ℝ) + Matrix.single j i 1,0,0))).trace =
      s * (A i j + A i j) := by
  let B := Matrix.single i j (1:ℝ) + Matrix.single j i 1
  have b : B.transpose = B := by simp [B,Matrix.transpose_add,add_comm]
  have E (X : V) : q (s • X) = s • q X := by ext a c; simp [q,mul_div_assoc]
  have Y : A j i = A i j := congrFun (congrFun h i) j
  change (A * q (s • packInitial (B,0,0))).trace = _
  rw [E,q_packInitial B b,Matrix.mul_smul,Matrix.trace_smul]
  simp only [B,Matrix.mul_add,Matrix.trace_add,Matrix.trace_mul_single,op_smul_eq_smul,
    smul_eq_mul,Y,one_mul]

theorem momentum_rate (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (ht : t ∈ Icc 0 T)
    (P : ∀ x : Spatial, primaryZero f (t,x)) (x : Spatial) :
    q (dt f.P (t,x)) - ∑ i, liePiMatrix f i (beta f i) (t,x) =
      -normalEuler κ e μ f (t,x) := by
  ext i j
  have D := metric_entry_test (smooth_dt hf.P) (field_derivative_periodic hf.P hp.P timeAxis) i j
  have Y := normal_test κ e μ hf hp i j
  have B := fun a => shift_test hf hp a i j
  have Z : Test (fun _ => (0:ℝ)) := Linked.const 0
  have L := Z.sub (D.add D)
  have J := fun a => Z.sub ((B a).add (B a))
  have R := (Y.add Y).add (Linked.sum J)
  suffices E : (0 - (q (dt f.P (t,x)) i j + q (dt f.P (t,x)) i j)) =
      normalEuler κ e μ f (t,x) i j + normalEuler κ e μ f (t,x) i j +
      ∑ a, (0 - (liePiMatrix f a (beta f a) (t,x) i j +
        liePiMatrix f a (beta f a) (t,x) i j)) by
    simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.neg_apply]
    simp only [zero_sub,Finset.sum_neg_distrib,Finset.sum_add_distrib] at E
    linarith
  apply localize L R t _ x
  intro r S
  let U := packInitial (Matrix.single i j (1:ℝ) + Matrix.single j i 1,0,0)
  have W : ContDiff ℝ ∞ (fun w => r w • U) := S.left.smul contDiff_const
  have pW : FieldPeriodic (fun w => r w • U) :=
    fun m a b h => congrArg (· • U) (S.periodic trivial m a b h)
  have A := momentum_work hk hf hp law ht P W pW
  have H (a) := (S.mul (J a)).left.continuous
  rw [show (fun z => r z * (normalEuler κ e μ f z i j + normalEuler κ e μ f z i j +
      ∑ a, (0 - (liePiMatrix f a (beta f a) z i j + liePiMatrix f a (beta f a) z i j)))) =
      (fun z => r z * (normalEuler κ e μ f z i j + normalEuler κ e μ f z i j) +
      ∑ a, r z * (0 - (liePiMatrix f a (beta f a) z i j + liePiMatrix f a (beta f a) z i j)))
      by simp only [mul_add,Finset.mul_sum],
      spatialIntegral_add (S.mul (Y.add Y)).left.continuous (continuous_finsetSum _ fun a _ => H a),
      spatialIntegral_sum _ H]
  simpa only [U,trace_unit _ (q_symmetric _),trace_unit _ (normal_sym κ e μ hf hp _),
    trace_unit _ (liePi_symmetric _ _ _ _),zero_sub,mul_neg] using A

#print axioms momentum_rate
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
