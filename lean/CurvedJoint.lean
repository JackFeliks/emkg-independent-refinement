import MagneticJoin
import IntrinsicRicci

/-! No external solution, postulated propagation, or chosen refinement
sequence. Both geometric and numerical conclusions refer to the same f. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}

open Subsidiary

structure MagneticSlab (T : ℝ) (f : Fields) : Prop where
  joined : Joined 1 2 1 T magneticData f
  propagated : ConstraintsOn 1 2 1 T f
  values : MagneticValues f
  window : MagneticWindow f T
  shear : ∀ u ∈ Ioc 0 T,
      q (f.X (u,fun _ => π/2)) 0 1 < -3*u ∧
      -2*u < q (f.X (u,0)) 0 1 ∧ q (f.X (u,0)) 0 1 < -(1/2)*u
  spatial : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc 0 T, ∀ x ∈ cube, ∀ i j : Axis,
      |spatialRicci (spatialLeviCivita f.X) i j (u,x)| ≤ C*u^2
  cells : CellJoint 1 2 1 T magneticData f

theorem curved_joint :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ x, fieldValue f (0,x) = magneticSlice magneticExample 1 2 1 x) ∧
      ∀ t ∈ Ioc 0 T, MagneticSlab t f := by
  have he : (2:ℝ) ≠ 0 := by norm_num
  refine ⟨magnetic_constrained magneticExample one_ne_zero he 1,?_⟩
  obtain ⟨R,f,hR,eq,H⟩ := magnetic_family magneticExample one_ne_zero he 1
  have S := (H R ⟨hR,le_rfl⟩).1.actual
  obtain ⟨r,hr,l,W⟩ := magnetic_window S
  obtain ⟨s,hs,_,Q⟩ := magnetic_metric_bounds S
  refine ⟨min r s,f,lt_min hr hs,eq,fun t ht => ?_⟩
  obtain ⟨a,b⟩ := le_min_iff.mp ht.2
  obtain ⟨J,cells⟩ := H t ⟨ht.1,a.trans l⟩
  exact ⟨J,J.actual.constraints,magnetic_values S,W.restrict a,
    fun u hu => Q u ⟨hu.1,hu.2.trans b⟩,magnetic_ricci_bound J.actual,cells⟩

/-- Both error bounds hold on one branch. The positive lower bound on
the uniform constant comes from node zero and survives arbitrary time refinement. -/
theorem MagneticSlab.refinement (H : MagneticSlab T f) :
    ∃ (U : Region) (C L : ℝ), Real.sqrt (1/4608) ≤ C ∧ 0 ≤ L ∧
      Tendsto (jointError T C) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
      Tendsto (gaussError 2 T C L) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
      ∃ n₀ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀,
        CellBranch U 1 2 1 T magneticData f n N (jointError T C (n,N)) L ∧
        gaussError 2 T C L (n,N) ≤ |(2:ℝ)| * (2*C+2*C*T+L)^2 *
          ((spacing n)^4 + (T/(N:ℝ))^2) := by
  obtain ⟨_,U,C,L,hC,hL,lim,glm,n₀,N₀,hN₀,run⟩ := H.cells
  refine ⟨U,C,L,?_,hL,lim,glm,n₀,N₀,hN₀,fun n hn N hN =>
    ⟨run n hn N hN,gaussError_order _ H.joined.actual.pos.le hC hL n N (hN₀.trans_le hN)⟩⟩
  apply magnetic_branch_joint_lower (U:=U) (n₀:=n₀) (N₀:=N₀) (T:=T) H.joined.actual.eq
  intro n hn N hN
  obtain ⟨x,ini,step,inside,c,lift,zero,_,all⟩ := run n hn N hN
  exact ⟨x,ini,step,inside,c,lift,zero,all⟩

/-- Direct existence statement on a single closed interval. -/
theorem curved_endpoint :
    ∃ (T : ℝ) (f : Fields), 0 < T ∧ MagneticSlab T f ∧
      VariationalLaw 1 2 1 T f ∧ ConstraintsOn 1 2 1 T f ∧
      JointLimit 1 2 1 T f ∧ CellJoint 1 2 1 T magneticData f := by
  obtain ⟨_,T,f,hT,_,B⟩ := curved_joint
  have H := B T ⟨hT,le_rfl⟩
  exact ⟨T,f,hT,H,H.joined.actual.law,H.propagated,H.joined.limit,H.cells⟩

#print axioms curved_joint
#print axioms MagneticSlab.refinement
#print axioms curved_endpoint
end EMKG.Full.Geometry.Charged.Jets.Cauchy
