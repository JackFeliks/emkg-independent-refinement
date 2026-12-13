import PhysicalBranch
import DoubleFilter
import LinearSamples

/-! No grid occurs in the choice of finite time problem. A uniform
sampling inequality is required on the weak spatial norm. The velocity
residual in the staggered observation is a conclusion. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open scoped Real
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {D : Type}

def FilterData (κ e μ t b c C a A r : ℝ) (f : Fields) (K : Set D)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint) (N m : ℕ) (k : ℝ) : Prop :=
  ∃ (E W X Y : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
    (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (F : E → E) (M : E → Form E) (weak : E →ₗ[ℝ] W)
    (y : ℕ → E) (O : Window X m) (I : Window Y m)
    (ℓ : E →ₗ[ℝ] X) (p : E →ₗ[ℝ] Y) (G : Y → X)
    (L : X →ₗ[ℝ] Spatial → CanonicalPoint),
    HasBallFP E ∧ Symbols F M weak y N k c C a A r ∧
    ExactFilter κ e μ t f F y N m k A ∧
    (∀ v, ‖ℓ v‖ ≤ ‖v‖) ∧
    (∀ n, spacing n ≤ 1 → ∀ i v, ‖J (moves n) (spacing n) i (sliceSampler n (L v))‖ ≤ b*‖v‖) ∧
    (∀ j ≤ N, ∃ v, L v = canonicalSlice f (j*k) ∧ ℓ (y j) = O.op v ∧ O.Moment b v) ∧
    (∀ j < N, ∀ w, ‖w-avg (y j) (y (j+1))‖ ≤ r →
      ∃ d ∈ K, ∃ (g : Fields) (s : ℝ), RegularFields g ∧ PeriodicFields g ∧
        EncodesSlice κ e μ t Z V R d g ∧ s ∈ Icc 0 t ∧ L (ℓ w) = canonicalSlice g s ∧
        L (G (p w)) = canonicalSlice (asFields (euler (continuumFlux κ e μ g))) s ∧
        ℓ (F w) = O.op (G (I.op (p w))) ∧ I.Moment b (p w) ∧ O.Moment b (G (I.op (p w))) ∧
        ‖G (I.op (p w)) - G (p w)‖ ≤ b*‖I.op (p w) - p w‖)

theorem ready_of_filter {κ e μ t b c C a A r : ℝ} {f : Fields} {K : Set D}
    {Z : D × ProfilePoint → Jet} {V : D × ProfilePoint → CanonicalPoint}
    {R : ℝ × (D × ProfilePoint) → CanonicalPoint} {n N m : ℕ} {k : ℝ}
    (hf : RegularFields f) (one : spacing n ≤ 1) (hm : 0 < (m:ℝ)) (hb : 1 ≤ b)
    (data : FilterData κ e μ t b c C a A r f K Z V R N m k) :
    Ready κ e μ t (b*b) (b*(b+b*b)) c C a A r f K Z V R n N m k := by
  obtain ⟨E,W,X,Y,_,_,_,_,_,_,_,_,F,M,weak,y,O,I,ℓ,p,G,L,fp,sym,path,low,obs,nodes,stages⟩ := data
  let S := (sliceSampler n).comp (L.comp ℓ)
  have pb : 0 ≤ b := zero_le_one.trans hb
  have hh : b ≤ b*b := le_mul_of_one_le_right pb hb
  refine ⟨E,W,_,_,_,_,F,M,weak,y,S,fp,sym,projected_of_filter path,?_,?_,?_⟩
  · intro i v
    exact (obs n one i (ℓ v)).trans (mul_le_mul hh (low v) (norm_nonneg _) (by positivity))
  · intro j hj i
    obtain ⟨v,hv,eq,mv⟩ := nodes j hj
    change ‖J _ _ _ (sliceSampler n (L (ℓ (y j))) - _)‖ ≤ _
    rw [← sliceSampler_eq n f (j*k) hf,← hv,← map_sub,← map_sub,eq,mul_assoc]
    exact (obs n one i _).trans (mul_le_mul_of_nonneg_left (O.error hm pb mv) pb)
  · intro j hj w hw
    obtain ⟨d,hd,g,s,hg,pg,rep,hs,state,vel,field,mv,mg,lip⟩ := stages j hj w hw
    refine ⟨d,hd,g,s,hg,pg,rep,hs,?_,?_⟩
    · change sliceSampler n (L (ℓ w)) = _
      rw [state,sliceSampler_eq n g s hg]
    · intro i
      have cont : ∀ i, Continuous ((asFields (euler (continuumFlux κ e μ g))).A i) := by
        intro u
        exact (continuous_apply u).comp (euler_smooth_periodic κ e μ g hg pg).1.continuous.snd.fst.fst
      change ‖J _ _ _ (sliceSampler n (L (ℓ (F w))) - _)‖ ≤ _
      rw [← sliceSampler_eq_of_continuous n _ s cont,← vel,← map_sub,← map_sub,field,
        mul_assoc b (b+b*b)]
      exact (obs n one i _).trans
        (mul_le_mul_of_nonneg_left (filtered_field O I hm pb G (p w) mv mg lip) pb)

#print axioms ready_of_filter
end EMKG.Full.PositiveStep
