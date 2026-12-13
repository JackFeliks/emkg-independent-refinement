import RawSymBlock

/-! Symmetrizers for the unmodified matter equations and for a
projection onto the alternating magnetic slots. The timelike condition
is used only for positivity. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}

theorem rawMetric_symm (κ : ℝ) (X : V) (u v : State) :
    rawMetric κ X u v = rawMetric κ X v u :=
  joint_symm κ X (mAction_symm X) u v

theorem rawMetric_add (κ : ℝ) (X : V) (u v w : State) :
    rawMetric κ X u (v+w) = rawMetric κ X u v + rawMetric κ X u w := by
  apply joint_add
  intro a b c
  rw [md_comm,md_add,md_comm b,md_comm c]

theorem rawMetric_smul (κ : ℝ) (X : V) (r : ℝ) (u v : State) :
    rawMetric κ X u (r • v) = r * rawMetric κ X u v := by
  apply joint_smul
  intro t a b
  rw [md_comm,md_scale,md_comm b]

theorem rawMetric_pos (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X) (ht : Timelike X)
    (u : State) (sk : skew u.2.2) (hu : u ≠ 0) : 0 < rawMetric κ X u u :=
  joint_pos hk hq hn (by simp [md,dot]) u hu (mAction_pos hq hn ht u.2.2 sk)

theorem rawMetric_matrix (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X)
    (ξ : Spatial) (u v : State) :
    rawMetric κ X (rawMatrix κ X ξ u) v = rawMetric κ X u (rawMatrix κ X ξ v) :=
  joint_matrix hk hq hn ξ (mRaw_symm X ξ) u v

theorem rawMatrix_skew (κ : ℝ) (X : V) (ξ : Spatial) (u : State) :
    skew (rawMatrix κ X ξ u).2.2 := scatter_skew _ _

theorem extendedMetric_symm (κ : ℝ) (X : V) (u v : State) :
    extendedMetric κ X u v = extendedMetric κ X v u :=
  joint_symm κ X (extendedMatter_symm X) u v

theorem extendedMetric_add (κ : ℝ) (X : V) (u v w : State) :
    extendedMetric κ X u (v+w) = extendedMetric κ X u v + extendedMetric κ X u w :=
  joint_add κ X (extendedMatter_add X) u v w

theorem extendedMetric_smul (κ : ℝ) (X : V) (r : ℝ) (u v : State) :
    extendedMetric κ X u (r • v) = r * extendedMetric κ X u v :=
  joint_smul κ X (extendedMatter_smul X) r u v

theorem extendedMetric_pos (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X)
    (ht : Timelike X) (u : State) (hu : u ≠ 0) : 0 < extendedMetric κ X u u :=
  joint_pos hk hq hn (by simp [extendedMatter,md,dot]) u hu (extendedMatter_pos hq hn ht u.2.2)

theorem extendedMetric_matrix (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X)
    (ξ : Spatial) (u v : State) :
    extendedMetric κ X (projectedMatrix κ X ξ u) v =
    extendedMetric κ X u (projectedMatrix κ X ξ v) :=
  joint_matrix hk hq hn ξ (extendedMatter_symbol X ξ) u v

theorem extendedMetric_agrees (κ : ℝ) (X : V) {u v : State} (hu : skew u.2.2)
    (hv : skew v.2.2) :
    extendedMetric κ X u v = rawMetric κ X u v :=
  congrArg (metric κ X (core u) (core v) + ·) (extendedMatter_agrees X hu hv)

theorem projectedMatrix_agrees (κ : ℝ) (X : V) (ξ : Spatial) {u : State} (h : skew u.2.2) :
    projectedMatrix κ X ξ u = rawMatrix κ X ξ u := by
  simp only [projectedMatrix,projectedMatter,rawMatrix,jointMatrix,mAlt_of_skew h]

def projectState : State →L[ℝ] State :=
  bounded {
    toFun := fun u => (u.1,u.2.1,mAlt u.2.2)
    map_add' := by
      intro u v
      exact Prod.ext rfl (Prod.ext rfl (map_add mAlt u.2.2 v.2.2))
    map_smul' := by
      intro t u
      exact Prod.ext rfl (Prod.ext rfl (map_smul mAlt t u.2.2)) }

def projectedRHS (κ e μ : ℝ) (s : State) (D : Axis → State) :=
  rawRHS κ e μ s (fun i => projectState (D i))

theorem projected_symbol (κ e μ : ℝ) (s : State) (ξ : Spatial) (u : State) :
    projectedRHS κ e μ s (fun i => ξ i • u) =
      rawSource κ e μ s + projectedMatrix κ s.1.1 ξ u := by
  simp only [projectedRHS,map_smul,raw_symbol]
  rfl

theorem projected_agrees (κ e μ : ℝ) (s : State) {D : Axis → State}
    (h : ∀ i, skew (D i).2.2) :
    projectedRHS κ e μ s D = rawRHS κ e μ s D := by
  have E : (fun i => projectState (D i)) = D :=
    funext fun i => Prod.ext rfl (Prod.ext rfl (mAlt_of_skew (h i)))
  rw [projectedRHS,E]

#print axioms rawMetric_pos
#print axioms rawMetric_matrix
#print axioms extendedMetric_pos
#print axioms extendedMetric_matrix
#print axioms projected_symbol
#print axioms projected_agrees
end EMKG.Full.Geometry.Charged.Jets.Hyper
