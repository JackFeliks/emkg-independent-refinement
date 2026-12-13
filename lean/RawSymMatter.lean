import HyperSystem

/-! The canonical matter Hessian is positive on the alternating
subspace. Project before applying the principal operator, and put
the positive zero-shift energy on the complementary symmetric tensors.
Both forms and both symbols agree on the physical subspace. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}

def mAlt : Matter →L[ℝ] Matter :=
  bounded {
    toFun := fun u => (u.1,u.2.1,u.2.2.1,fun i j => (u.2.2.2 i j - u.2.2.2 j i) / 2)
    map_add' := by
      intro u v
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => funext fun j => ?_)))
      simp only [Prod.snd_add,Pi.add_apply]
      ring
    map_smul' := by
      intro t u
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => funext fun j => ?_)))
      simp only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }

def mSym : Matter →L[ℝ] Matter := ContinuousLinearMap.id ℝ Matter - mAlt

theorem mAlt_skew (u : Matter) : skew (mAlt u) := by
  intro i j
  change (u.2.2.2 i j-u.2.2.2 j i)/2 + (u.2.2.2 j i-u.2.2.2 i j)/2 = 0
  ring

theorem mAlt_of_skew {u : Matter} (h : skew u) : mAlt u = u := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => funext fun j => ?_)))
  change (u.2.2.2 i j-u.2.2.2 j i)/2 = u.2.2.2 i j
  linarith only [h i j]

theorem mSym_of_skew {u : Matter} (h : skew u) : mSym u = 0 := by
  change u - mAlt u = 0
  exact sub_eq_zero.mpr (mAlt_of_skew h).symm

theorem scatter_skew (ξ : Spatial) (u : Matter) : skew (mScatter ξ u) := by
  intro i j
  simp only [mScatter]
  ring

def projectedMatter (X : V) (ξ : Spatial) (u : Matter) : Matter :=
  mScatter ξ (mAction X (mAlt u))

def extendedMatter (X : V) (u v : Matter) : ℝ :=
  md (mAction X (mAlt u)) (mAlt v) + md (rest X (mSym u)) (mSym v)

theorem extendedMatter_symm (X : V) (u v : Matter) :
    extendedMatter X u v = extendedMatter X v u :=
  congrArg₂ (· + ·) (mAction_symm X _ _) (rest_symm X _ _)

theorem extendedMatter_add (X : V) (u v w : Matter) :
    extendedMatter X u (v+w) = extendedMatter X u v + extendedMatter X u w := by
  have E (a b c : Matter) : md a (b+c) = md a b + md a c := by
    rw [md_comm,md_add,md_comm b,md_comm c]
  simp only [extendedMatter,map_add,E]
  ring

theorem extendedMatter_smul (X : V) (r : ℝ) (u v : Matter) :
    extendedMatter X u (r • v) = r * extendedMatter X u v := by
  have E (a b : Matter) : md a (r • b) = r * md a b := by rw [md_comm,md_scale,md_comm b]
  simp only [extendedMatter,map_smul,E,mul_add]

theorem extendedMatter_agrees (X : V) {u v : Matter} (hu : skew u) (hv : skew v) :
    extendedMatter X u v = md (mAction X u) v := by
  rw [extendedMatter,mAlt_of_skew hu,mAlt_of_skew hv,mSym_of_skew hv]
  simp [md,dot]

theorem extendedMatter_pos (hq : (q X).PosDef) (hn : 0 < N X) (ht : Timelike X)
    (u : Matter) (hu : u ≠ 0) : 0 < extendedMatter X u u := by
  by_cases a : mAlt u = 0
  · have b : mSym u = u := by change u - mAlt u = u; rw [a,sub_zero]
    simpa [extendedMatter,a,b,md,dot] using rest_pos hq hn u hu
  have p := mAction_pos hq hn ht (mAlt u) (mAlt_skew u) a
  refine add_pos_of_pos_of_nonneg p ?_
  by_cases b : mSym u = 0
  · simp [b,md,dot]
  exact (rest_pos hq hn _ b).le

theorem extendedMatter_symbol (X : V) (ξ : Spatial) (u v : Matter) :
    extendedMatter X (projectedMatter X ξ u) v =
    extendedMatter X u (projectedMatter X ξ v) := by
  have Z (a : Matter) : md a 0 = 0 := by simp [md,dot]
  have F (a : Matter) : md (rest X 0) a = 0 := by rw [rest_symm,Z]
  simp only [extendedMatter,projectedMatter,mAlt_of_skew (scatter_skew _ _),
    mSym_of_skew (scatter_skew _ _),F,Z,mRaw_symm]

#print axioms extendedMatter_pos
#print axioms extendedMatter_symbol
end EMKG.Full.Geometry.Charged.Jets.Hyper
