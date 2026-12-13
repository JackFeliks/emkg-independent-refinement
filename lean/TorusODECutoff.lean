import TorusODEBase
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Compact extension of a locally smooth autonomous field from a closed
neighbourhood of the prescribed compact set. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Metric
open scoped ContDiff Topology NNReal Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}

namespace Flow
variable [FiniteDimensional ℝ E]

theorem cutoff {F : E → E} {U K : Set E} (ho : IsOpen U) (hc : IsCompact K)
    (hi : K ⊆ U) (hK : K.Nonempty) (hf : ContDiffOn ℝ ∞ F U) :
    ∃ (G : E → E) (C : Set E), ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      IsClosed C ∧ K ⊆ interior C ∧ C ⊆ U ∧ EqOn G F C := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_ball 0
  obtain ⟨p,hp,hs,hp'⟩ := (ho.inter (isOpen_ball (x:=(0:E)) (ε:=R))).exists_contDiff_support_eq
    (n:=⊤)
  obtain ⟨y,hy,low⟩ := hc.exists_isMinOn hK hs.continuous.continuousOn
  have pos : 0 < p y := by
    have H : y ∈ Function.support p := hp.symm ▸ (show y ∈ U ∩ ball 0 R from ⟨hi hy,hR hy⟩)
    exact lt_of_le_of_ne (hp' ⟨y,rfl⟩).1 (Ne.symm H)
  let d := p y / 3
  have hd : 0 < d := by unfold d; positivity
  let χ : E → ℝ := fun x => Real.smoothTransition (p x / d - 1)
  have sch : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((hs.div_const d).sub contDiff_const)
  let G := fun x => χ x • F x
  have gz {x} (hx : p x ≤ d) : G x = 0 := by
    have M : p x / d - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hd).mpr (by simpa using hx))
    simp only [G,χ,Real.smoothTransition.zero_of_nonpos M,zero_smul]
  have active {x} (hx : 0 < p x) : x ∈ U ∩ ball 0 R := by
    rw [← hp]
    exact hx.ne'
  refine ⟨G,{x | 2*d ≤ p x},?_,?_,isClosed_le continuous_const hs.continuous,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases h : x ∈ U
    · exact sch.contDiffAt.smul (hf.contDiffAt (ho.mem_nhds h))
    have less : p x < d := (le_of_not_gt (fun b => h (active b).1)).trans_lt hd
    apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
    filter_upwards [hs.continuous.continuousAt.eventually (gt_mem_nhds less)] with z hz
    exact gz hz.le
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) R)
    intro x hx
    exact ball_subset_closedBall (active (hd.trans (lt_of_not_ge (fun a => hx (gz a))))).2
  · intro x hx
    have l : 2*d < p x := lt_of_lt_of_le (by unfold d; linarith : 2*d < p y) (low hx)
    exact mem_interior_iff_mem_nhds.mpr
      (hs.continuous.continuousAt (Ici_mem_nhds l))
  · intro x hx
    exact (active (lt_of_lt_of_le (by positivity : 0 < 2*d) hx)).1
  · intro x hx
    change 2*d ≤ p x at hx
    have h : 1 ≤ p x / d - 1 := by
      rw [le_sub_iff_add_le,le_div_iff₀ hd]
      linarith
    simp only [G,χ,Real.smoothTransition.one_of_one_le h,one_smul]

#print axioms cutoff
end Flow
end EMKG.Full.Geometry.Charged.Jets.Torus
