import TimeNodes

/-! The flow need preserve the compatible subspace only on the tested
stage neighborhoods. Restricting the energy tube leaves the constants
unchanged. Outside the tested set the auxiliary map can take any value. -/
noncomputable section
namespace EMKG.TimeRef
open Metric Set
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem HasBallFP.subspace {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (fp : HasBallFP V) (K : Submodule ℝ V) [K.HasOrthogonalProjection] : HasBallFP K := by
  intro r hr f cf maps
  let p := K.orthogonalProjectionOnto
  have pm : MapsTo p (closedBall 0 r) (closedBall 0 r) := by
    intro x h
    rw [mem_closedBall,dist_zero_right] at h ⊢
    exact (K.norm_orthogonalProjectionOnto_apply_le x).trans h
  have cm : MapsTo K.subtypeL (closedBall 0 r) (closedBall 0 r) := by
    intro x h
    rw [mem_closedBall,dist_zero_right] at h ⊢
    exact h
  have hg := maps.comp pm
  have cg := K.subtypeL.continuous.continuousOn.comp (cf.comp p.continuous.continuousOn pm) hg
  obtain ⟨z,hz,hfix⟩ := fp r hr _ cg (cm.comp hg)
  refine ⟨p z,pm hz,?_⟩
  have eq := congrArg p hfix
  exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (f (p z))).symm.trans eq

open scoped Classical in
def restrictFn (K : Submodule ℝ E) (x : E) : K := if h : x ∈ K then ⟨x,h⟩ else 0

theorem restrictFn_eq {K : Submodule ℝ E} {x : E} (h : x ∈ K) :
    (restrictFn K x : E) = x := by rw [restrictFn,dif_pos h]

def restrictFlow (K : Submodule ℝ E) (F : E → E) (u : K) : K := restrictFn K (F u)
def restrictEnergy (K : Submodule ℝ E) (M : E → Form E) (u : K) : Form K :=
  (M u).bilinearComp K.subtypeL K.subtypeL

def Tangent (K : Submodule ℝ E) (F : E → E) (y : ℕ → E) (N : ℕ) (r : ℝ) :=
  ∀ i < N, ∀ w ∈ K, ‖w - avg (y i) (y (i+1))‖ ≤ r → F w ∈ K

variable {F : E → E} {M : E → Form E} {weak : E →ₗ[ℝ] W} {y : ℕ → E}
  {N : ℕ} {k c C L A r : ℝ} {K : Submodule ℝ E}

theorem avg_in (hy : ∀ i ≤ N, y i ∈ K) {i : ℕ} (hi : i < N) :
    (avg (restrictFn K (y i)) (restrictFn K (y (i+1))) : K).val =
      avg (y i) (y (i+1)) := by
  simp only [avg,Submodule.coe_smul,Submodule.coe_add,
    restrictFn_eq (hy i hi.le),restrictFn_eq (hy (i+1) hi)]

theorem restricted_stage (hy : ∀ i ≤ N, y i ∈ K) (tan : Tangent K F y N r)
    {i : ℕ} (hi : i < N) (z : K) (hz : ‖z‖ ≤ r) :
    (restrictFlow K F (avg (restrictFn K (y i)) (restrictFn K (y (i+1)))+z) : E) =
      F (avg (y i) (y (i+1))+(z:E)) := by
  rw [restrictFlow,Submodule.coe_add,avg_in hy hi]
  apply restrictFn_eq
  refine tan i hi _ (K.add_mem (K.smul_mem _ (K.add_mem (hy i hi.le) (hy _ hi))) z.property) ?_
  simpa only [add_sub_cancel_left,Submodule.norm_coe] using hz

theorem restricted_center (hy : ∀ i ≤ N, y i ∈ K) (tan : Tangent K F y N r)
    (hr : 0 ≤ r) {i : ℕ} (hi : i < N) :
    (restrictFlow K F (avg (restrictFn K (y i)) (restrictFn K (y (i+1)))) : E) =
      F (avg (y i) (y (i+1))) := by
  simpa only [add_zero,Submodule.coe_zero] using
    restricted_stage hy tan hi 0 (by simpa only [norm_zero] using hr)

theorem Tube.restrict (h : Tube F M weak y N k c C L A r)
    (hy : ∀ i ≤ N, y i ∈ K) (tan : Tangent K F y N r) (hr : 0 ≤ r) :
    Tube (restrictFlow K F) (restrictEnergy K M) (weak.comp K.subtype)
      (fun i => restrictFn K (y i)) N k c C L A r := by
  constructor
  · intro i hi e he
    change c*‖e‖^2 ≤ M ((restrictFn K (y i) : E) + (e:E)) e e
    rw [restrictFn_eq (hy i hi)]
    exact h.node i hi _ he
  · intro i hi z hz
    obtain ⟨lower,upper,sym,one,speed,lip⟩ := h.stage i hi z hz
    dsimp only
    have eq := restricted_stage hy tan hi z hz
    have eq' := restricted_center hy tan hr hi
    let a := avg (restrictFn K (y i)) (restrictFn K (y (i+1)))
    have ac : (a : E) = avg (y i) (y (i+1)) := avg_in hy hi
    have wc : ((a+z : K) : E) = avg (y i) (y (i+1)) + (z:E) := by
      rw [Submodule.coe_add,ac]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change _ ≤ M ((a+z : K) : E) z z
      rw [wc]
      exact lower
    · intro v
      change M ((a+z : K) : E) z v ≤ _
      rw [wc]
      exact upper _
    · intro v u
      change M ((a+z : K) : E) v u = M ((a+z : K) : E) u v
      rw [wc]
      exact sym _ _
    · change M ((a+z : K) : E) z
        ((restrictFlow K F (a+z) : E)-(restrictFlow K F a : E)) ≤ _
      rw [wc,show (restrictFlow K F (a+z) : E) = _ from eq,
        show (restrictFlow K F a : E) = _ from eq']
      exact one
    · change ‖weak (restrictFlow K F (a+z) : E)‖ ≤ _
      rw [show (restrictFlow K F (a+z) : E) = _ from eq]
      exact speed
    · intro v hv e
      change ‖weak ((v:E)-((a+z : K) : E))‖ ≤ _ at hv
      change |M v e e - M ((a+z : K) : E) e e| ≤ C*‖weak ((v:E)-((a+z : K) : E))‖*‖e‖^2
      rw [wc] at hv ⊢
      exact lip _ hv _
  · intro i hi
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have map : MapsTo ((↑) : K → E) (closedBall 0 r) (closedBall 0 r) := by
      intro z hz
      rw [mem_closedBall,dist_zero_right] at hz ⊢
      exact hz
    apply ((h.cont i hi).comp continuous_subtype_val.continuousOn map).congr
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact restricted_stage hy tan hi z hz
  · intro i hi
    rw [Submodule.coe_norm,Submodule.coe_sub,Submodule.coe_smul,Submodule.coe_sub,
      restrictFn_eq (hy (i+1) hi),restrictFn_eq (hy i hi.le),restricted_center hy tan hr hi]
    exact h.residual i hi

#print axioms HasBallFP.subspace
#print axioms restricted_stage
#print axioms Tube.restrict
end EMKG.TimeRef
