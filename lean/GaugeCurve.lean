import GaugeSplit

/-! Any smooth periodic tangent velocity at a slice can be realized by a
regular curve of fields. The curve has no evolution law imposed on it. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}

open Metric

theorem realize (hf : RegularFields f) (hp : PeriodicFields f) {w : Velocity}
    (hw : ContDiff ℝ ∞ w) (pw : FieldPeriodic w) (t : ℝ) :
    ∃ g : Fields, RegularFields g ∧ PeriodicFields g ∧
      (∀ x, fieldValue g (t,x) = fieldValue f (t,x)) ∧ ∀ x, timeField g (t,x) = w (t,x) := by
  obtain ⟨v,hv,pv,g,near⟩ := anchored hf hp (u:=unpack w) hw (unpack_periodic pw) t
  obtain ⟨d,p,U⟩ := Metric.eventually_nhds_iff.mp near
  let a := d/2
  have pos : 0 < a := by unfold a; positivity
  let c (r : ℝ) := a * Real.sin ((r-t)/a)
  have hc : ContDiff ℝ ∞ c := by unfold c; fun_prop
  have Et (r : ℝ) : RegularFields (perturb f v (c r)) := by
    refine (U ?_).1
    rw [Real.dist_eq,sub_zero]
    unfold c
    rw [abs_mul,abs_of_pos pos]
    exact (mul_le_of_le_one_right pos.le (Real.abs_sin_le_one _)).trans_lt (by unfold a; linarith)
  let F : Velocity := fun z => fieldValue f (t,z.2) + c z.1 • fieldValue v (t,z.2)
  have hF : ContDiff ℝ ∞ F :=
    ((field_smooth hf).comp (contDiff_const.prodMk contDiff_snd)).add
      ((hc.comp contDiff_fst).smul (hv.comp (contDiff_const.prodMk contDiff_snd)))
  have P : FieldPeriodic F := by
    intro r x y h
    simp only [F,field_periodic hp t x y h,field_periodic pv t x y h]
  have R : RegularFields (unpack F) :=
    ⟨hF.fst.fst,hF.fst.snd,fun j => contDiff_pi.mp hF.snd.fst.fst j,hF.snd.fst.snd,
      fun j => contDiff_pi.mp hF.snd.snd.fst j,hF.snd.snd.snd,
      fun z => (Et z.1).det (t,z.2),fun z => (Et z.1).lapse (t,z.2)⟩
  refine ⟨_,R,unpack_periodic P,fun x => ?_,fun x => ?_⟩
  · simp [fieldValue_unpack,F,c]
  have D : HasDerivAt c 1 t := by
    have D := ((((hasDerivAt_id' t).sub_const t).div_const a).sin).const_mul a
    exact D.congr_deriv (by simp [pos.ne'])
  have Z := (hF.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ x))
  rw [← dt_field R,fieldValue_unpack]
  exact Z.unique (((D.smul_const (fieldValue v (t,x))).const_add
    (fieldValue f (t,x))).congr_deriv (by rw [one_smul]; exact g x))

variable {g : Fields} {t : ℝ}

theorem H_slice (κ e μ : ℝ) (hg : RegularFields g) (hf : RegularFields f)
    (E : ∀ x, fieldValue g (t,x) = fieldValue f (t,x)) (x : Spatial) :
    H κ e μ g (t,x) = H κ e μ f (t,x) := by
  have W : SliceEq (restart t g) (restart t f) := by
    intro y
    rw [restart_value,restart_value,zero_add]
    exact E y
  have L := (gravity_trace κ e μ (restart_regular t hg) (restart_regular t hf) W x).1
  simp only [restart_hamC,Prod.mk_add_mk,zero_add,add_zero] at L
  have Q : g.X (t,x) = f.X (t,x) := congrArg (fun u => u.1.1) (E x)
  rw [H,H,volume,volume,L,Q]

theorem lie_slice (e : ℝ) (hg : RegularFields g) (hf : RegularFields f)
    (E : ∀ x, fieldValue g (t,x) = fieldValue f (t,x)) (i : Axis) (S : Test s) (x : Spatial) :
    lieVelocity e g i s (t,x) = lieVelocity e f i s (t,x) := by
  have X (y) := congrArg (fun u => u.1.1) (E y)
  have P (y) : g.P (t,y) = f.P (t,y) := congrArg (fun u => u.1.2) (E y)
  have A (j : Axis) (y) : g.A j (t,y) = f.A j (t,y) := congrArg (fun u => u.2.1.1 j) (E y)
  have V (j : Axis) (y) : g.E j (t,y) = f.E j (t,y) := congrArg (fun u => u.2.2.1 j) (E y)
  have φ (y) : g.φ (t,y) = f.φ (t,y) := congrArg (fun u => u.2.1.2) (E y)
  have p (y) : g.p (t,y) = f.p (t,y) := congrArg (fun u => u.2.2.2) (E y)
  have U (a : Fields) (h : RegularFields a) (j k) :
      ContDiff ℝ ∞ (fun w => s w * q (a.P w) j k) :=
    S.left.mul (contDiff_iff_contDiffAt.mpr fun _ => cd_q h.P.contDiffAt j k)
  have C (j k) := spatial_trace (U g hg j k) (U f hf j k)
    (t:=t) (fun y => by rw [P]) x i
  have L (j) := spatial_trace (S.left.mul (hg.E j)) (S.left.mul (hf.E j))
    (t:=t) (fun y => by rw [V]) x i
  have R (j) := spatial_trace (S.left.mul (hg.A i)) (S.left.mul (hf.A i))
    (t:=t) (fun y => by rw [A]) x j
  have D : spatialD (fun z => s z • g.p z) (t,x) i =
      spatialD (fun z => s z • f.p z) (t,x) i :=
    spatial_trace (f:=fun z => s z • g.p z) (g:=fun z => s z • f.p z)
      (S.left.smul hg.p) (S.left.smul hf.p) (t:=t) (fun y => by rw [p]) x i
  have Y : g.X (t,x) = f.X (t,x) := X x
  simp only [lieVelocity,lieQMatrix,lieQ,liePiMatrix,liePi,lieA,liePhi,lieE,lieScalarP,dx,
    spatial_trace hg.X hf.X X x,fun j => spatial_trace (hg.A j) (hf.A j) (A j) x,
    spatial_trace hg.φ hf.φ φ x,C,L,R,D,Y,P,A,V,φ,p,
    (constraint_slice_transfer 1 e 1 hg hf E x).2.2]

#print axioms realize
#print axioms lie_slice

end ADM

end EMKG.Full.Geometry.Charged.Jets
