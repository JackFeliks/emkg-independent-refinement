import HyperBase

/-! Matter Hessian on the independent high slots, with the shift term
separated. The magnetic tensor has all nine entries at this stage. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


theorem dot_scale (r : ℝ) (u v : Plane) : dot (r • u) v = r * dot u v := by
  simp [dot]
  ring

theorem dot_plus (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  simp [dot]
  ring

theorem dot_axes (u : Axis → Plane) (v : Plane) :
    dot (∑ i, u i) v = ∑ i, dot (u i) v := by
  simp only [dot,Prod.fst_sum,Prod.snd_sum,Finset.sum_mul,Finset.sum_add_distrib]

theorem dot_flip (u v : Plane) : dot u v = dot v u := by simp only [dot,mul_comm]

theorem md_add (u v w : Matter) : md (u+v) w = md u w + md v w := by
  simp only [md,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,dot_plus,Finset.sum_add_distrib]
  ring

theorem md_scale (t : ℝ) (u v : Matter) : md (t • u) v = t * md u v := by
  simp only [md,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,dot_scale,
    mul_assoc,← mul_add,← Finset.mul_sum]

def rest (X : V) (u : Matter) : Matter :=
  ((N X / vol X) • u.1,
    fun i => (N X * vol X) • (∑ j, inv X i j • u.2.1 j),
    fun i => (N X / vol X) * (∑ j, q X i j * u.2.2.1 j),
    fun i j => (N X * vol X / 2) *
      (∑ k, ∑ l, inv X i k * inv X j l * u.2.2.2 k l))

def mixed (β : Spatial) (u : Matter) : Matter :=
  (∑ i, β i • u.2.1 i,
    fun i => β i • u.1,
    fun j => ∑ i, β i * u.2.2.2 i j,
    fun i j => β i * u.2.2.1 j)

def mAction (X : V) (u : Matter) := rest X u + mixed (shift X) u

def matForm (X : V) (u v : Matter) : ℝ :=
  (N X / vol X) * dot u.1 v.1 +
  (N X * vol X) * (∑ i, ∑ j, inv X i j * dot (v.2.1 i) (u.2.1 j)) +
  (N X / vol X) * (∑ i, ∑ j, q X i j * v.2.2.1 i * u.2.2.1 j) +
  (N X * vol X / 2) * (∑ i, ∑ j, ∑ k, ∑ l,
    inv X i k * inv X j l * v.2.2.2 i j * u.2.2.2 k l)

def transportForm (β : Spatial) (u v : Matter) : ℝ :=
  ∑ i, β i * ((∑ j, u.2.2.1 j * v.2.2.2 i j) + dot u.1 (v.2.1 i))

theorem rest_pair (X : V) (u v : Matter) : md (rest X u) v = matForm X u v := by
  simp only [rest,md,matForm,dot_scale,dot_axes,Finset.sum_mul,Finset.mul_sum]
  simp only [dot_flip,mul_comm,mul_left_comm,mul_assoc]

theorem mixed_pair (β : Spatial) (u v : Matter) :
    md (mixed β u) v = transportForm β u v + transportForm β v u := by
  simp only [md,mixed,transportForm,dot_axes,dot_scale,mul_add,sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm (f:=fun j i => β i * u.2.2.2 i j * v.2.2.1 j)]
  simp only [dot_flip,mul_comm,mul_left_comm,mul_assoc]
  ring

private theorem inv_symm (X : V) (i j : Axis) : inv X i j = inv X j i := by
  have E : ((q X)⁻¹).transpose = (q X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,q_symmetric]
  exact congrFun (congrFun E j) i

private theorem switch (f : Axis → Axis → Axis → Axis → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s:=univ) (t:=univ)
      (f:=fun p r : Axis × Axis => f p.1 p.2 r.1 r.2))

theorem rest_symm (X : V) (u v : Matter) : md (rest X u) v = md (rest X v) u := by
  rw [rest_pair,rest_pair]
  unfold matForm
  rw [sum_comm (f:=fun i j => inv X i j * dot (v.2.1 i) (u.2.1 j)),
    sum_comm (f:=fun i j => q X i j * v.2.2.1 i * u.2.2.1 j),
    switch (fun i j k l => inv X i k * inv X j l * v.2.2.2 i j * u.2.2.2 k l)]
  have Q (i j : Axis) : q X i j = q X j i := congrFun (congrFun (q_symmetric X) j) i
  simp only [dot_flip,Q,inv_symm,mul_assoc,mul_comm,mul_left_comm]

theorem mAction_symm (X : V) (u v : Matter) :
    md (mAction X u) v = md (mAction X v) u := by
  rw [mAction,mAction,md_add,md_add,mixed_pair,mixed_pair,rest_symm]
  ring

theorem mAction_add (X : V) (u v : Matter) : mAction X (u+v) = mAction X u + mAction X v := by
  apply md_ext
  intro w
  rw [mAction_symm,md_comm,md_add,md_add,md_comm u,md_comm v,
    mAction_symm X w u,mAction_symm X w v]

theorem mAction_smul (X : V) (r : ℝ) (v : Matter) : mAction X (r • v) = r • mAction X v := by
  apply md_ext
  intro w
  rw [mAction_symm,md_comm,md_scale,md_scale,md_comm v,mAction_symm X w v]

#print axioms mAction_symm
end EMKG.Full.Geometry.Charged.Jets.Hyper
