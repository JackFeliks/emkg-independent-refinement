import TimeNodes
import TorusLimit
import Retraction

/-! A single family of lattice ball fixed point assumptions suffices
for all finite dimensional comparison spaces. No uniformity in the
auxiliary retraction radius is required. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Metric TimeRef
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem grid_embedding (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (n : ℕ) (u : E → Phase (Grid n)) (v : Phase (Grid n) → E),
      Continuous u ∧ Continuous v ∧ Function.LeftInverse v u := by
  let d := Module.finrank ℝ E
  let b := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let send := fun x : E => fun g : Grid d =>
    if h : (g 0).val < d then b x ⟨(g 0).val,h⟩ else 0
  let read := fun q : Phase (Grid d) => fun i : Fin d =>
    q.2.1.1 0 (fun _ => i.castSucc)
  refine ⟨d,(fun x => (0,(((fun _ => send x),0),0))),fun q => b.symm (read q),?_,?_,?_⟩
  · have cs : Continuous send := by
      refine continuous_pi fun g => ?_
      dsimp only [send]
      split
      · exact (continuous_apply _).comp b.continuous
      · exact continuous_const
    exact continuous_const.prodMk (((continuous_pi (fun _ => cs)).prodMk continuous_const).prodMk continuous_const)
  · apply b.symm.continuous.comp
    refine continuous_pi fun i => ?_
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd.fst.fst)
  · intro x
    apply b.symm_apply_eq.mpr
    funext i
    change (if h : i.val < d then b x ⟨i.val,h⟩ else 0) = _
    rw [dif_pos i.isLt]

theorem radius_retract {r : ℝ} (hr : 0 < r) :
    ∃ p : E → E, Continuous p ∧ (∀ x, p x ∈ closedBall 0 r) ∧
      ∀ x ∈ closedBall 0 r, p x = x := by
  let l := fun x : E => r / max r ‖x‖
  have pos (x : E) : 0 < max r ‖x‖ := hr.trans_le (le_max_left _ _)
  have cl : Continuous l :=
    continuous_const.div (continuous_const.sup continuous_norm) (fun x => (pos x).ne')
  refine ⟨fun x => l x • x,cl.smul continuous_id,?_,?_⟩
  · intro x
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (div_pos hr (pos x)).le]
    exact (mul_le_mul_of_nonneg_left (le_max_right r ‖x‖) (div_pos hr (pos x)).le).trans_eq
      (div_mul_cancel₀ _ (pos x).ne')
  · intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    change l x • x = x
    rw [show l x = 1 by unfold l; rw [max_eq_left hx,div_self hr.ne'],one_smul]

theorem grid_hasBallFP (fp : ∀ n, BallFP (moves n) (spacing n)) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    HasBallFP E := by
  intro r hr f cf maps
  obtain ⟨n,u,v,cu,cv,inverse⟩ := grid_embedding E
  obtain ⟨p,cp,hp,idp⟩ := radius_retract (E:=E) hr
  let D := defectSq (moves n) (spacing n)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) r).exists_bound_of_continuousOn
    (f:=D ∘ u) ((defect_continuous _ _).comp cu).continuousOn
  let R := |B|+1
  let S := {q : Phase (Grid n) | D (q-0) ≤ R^2}
  have hR : 0 < R := by unfold R; positivity
  have pm : MapsTo (p ∘ v) S (closedBall 0 r) := fun _ _ => hp _
  have um : MapsTo u (closedBall (0:E) r) S := by
    intro x hx
    change D (u x - 0) ≤ R^2
    rw [sub_zero]
    have h := (le_abs_self (D (u x))).trans (hB x hx)
    unfold R
    nlinarith only [h,le_abs_self B,abs_nonneg B,sq_nonneg |B|]
  have cont := cu.continuousOn.comp (cf.comp (cp.comp cv).continuousOn pm) (maps.comp pm)
  obtain ⟨q,hq,eq⟩ := fp n 0 R hR _ cont (um.comp (maps.comp pm))
  let x := p (v q)
  have hx : x ∈ closedBall 0 r := pm hq
  have heq : f x = v q := (inverse (f x)).symm.trans (congrArg v eq)
  refine ⟨x,hx,?_⟩
  exact (idp (f x) (maps hx)).symm.trans (congrArg p heq)

#print axioms grid_embedding
#print axioms radius_retract
#print axioms grid_hasBallFP
end EMKG.Full.PositiveStep
