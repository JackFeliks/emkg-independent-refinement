import DirectLimit

/-! Quadratic functions on real lines contribute no third derivative. -/
noncomputable section
namespace EMKG.Full.Length
open PositiveStep Relative
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

def LineQuad (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, ∀ t, f t = a + t*b + t*(t*c)

theorem LineQuad.const (a : ℝ) : LineQuad (fun _ => a) :=
  ⟨a,0,0,fun _ => by ring⟩

theorem LineQuad.add {f g : ℝ → ℝ} (hf : LineQuad f) (hg : LineQuad g) :
    LineQuad (fun t => f t + g t) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,k,l⟩ := hg
  exact ⟨a+d,b+e,c+k,fun t => by simp only [h t,l t]; ring⟩

theorem LineQuad.scale (r : ℝ) {f : ℝ → ℝ} (hf : LineQuad f) :
    LineQuad (fun t => r * f t) := by
  obtain ⟨a,b,c,h⟩ := hf
  exact ⟨r*a,r*b,r*c,fun t => by simp only [h t]; ring⟩

theorem LineQuad.sum {α : Type} [Fintype α] {f : α → ℝ → ℝ}
    (h : ∀ i, LineQuad (f i)) : LineQuad (fun t => ∑ i, f i t) := by
  unfold LineQuad at h
  choose a b c H using h
  refine ⟨∑ i, a i, ∑ i, b i, ∑ i, c i, fun t => ?_⟩
  simp only [H,Finset.sum_add_distrib,Finset.mul_sum]

theorem LineQuad.dsq (a b c : ℝ) :
    LineQuad (fun t => (a + t*b - c) * (a + t*b - c)) :=
  ⟨(a-c)^2,2*(a-c)*b,b^2,fun _ => by ring⟩

theorem LineQuad.dprod (r a b c d e k : ℝ) :
    LineQuad (fun t => r * (a + t*b - c) * (d + t*e - k)) :=
  ⟨r*(a-c)*(d-k),r*((a-c)*e + (d-k)*b),r*b*e,fun _ => by ring⟩

private def TripleDer (f g h k : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt f (g t) t) ∧ (∀ t, HasDerivAt g (h t) t) ∧ (∀ t, HasDerivAt h (k t) t)

private theorem TripleDer.sub {f g h k l m n o : ℝ → ℝ}
    (hf : TripleDer f g h k) (hl : TripleDer l m n o) :
    TripleDer (fun t => f t - l t) (fun t => g t - m t) (fun t => h t - n t)
      (fun t => k t - o t) :=
  ⟨fun t => (hf.1 t).sub (hl.1 t), fun t => (hf.2.1 t).sub (hl.2.1 t),
    fun t => (hf.2.2 t).sub (hl.2.2 t)⟩

private theorem LineQuad.zero {f g h k : ℝ → ℝ} (hf : LineQuad f)
    (hd : TripleDer f g h k) : k 0 = 0 := by
  obtain ⟨a,b,c,hf⟩ := hf
  have g' : g = fun t => b + t * (2*c) := by
    funext t
    apply (hd.1 t).unique
    rw [show f = _ from funext hf]
    have hi := hasDerivAt_id' t
    have H := ((hi.mul_const b).const_add a).add (hi.mul (hi.mul_const c))
    convert! H using 1
    ring
  have h' : h = fun _ => 2*c := by
    funext t
    apply (hd.2.1 t).unique
    rw [g']
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (2*c)).const_add b
  apply (hd.2.2 0).unique
  rw [h']
  exact hasDerivAt_const _ _

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem triple_line (f : E → ℝ) (a w : E)
    (hf : ∀ t : ℝ, ContDiffAt ℝ 3 f (a + t • w)) :
    TripleDer (fun t => f (a + t • w)) (fun t => grad f (a + t • w) w)
      (fun t => hess f (a + t • w) w w)
      (fun t => fderiv ℝ (hess f) (a + t • w) w w w) := by
  have hc (t : ℝ) : HasDerivAt (fun s : ℝ => a + s • w) w t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add a
  have h₁ (t : ℝ) : ContDiffAt ℝ 2 (grad f) (a+t•w) := (hf t).fderiv_right (by norm_num)
  refine ⟨fun t => ((hf t).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc t),
    fun t => ?_, fun t => ?_⟩
  · have h := ((h₁ t).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc t)
    simpa only [map_zero,add_zero,zero_add] using! h.clm_apply (hasDerivAt_const t w)
  · have h₂ : ContDiffAt ℝ 1 (hess f) (a+t•w) := (h₁ t).fderiv_right (by norm_num)
    have h := (h₂.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hc t)
    have c := hasDerivAt_const t w
    simpa only [map_zero,add_zero,zero_add] using! (h.clm_apply c).clm_apply c

theorem third_of_quad (f : E → ℝ) (g : F → ℝ) (a w : E) (b v : F)
    (hf : ∀ t : ℝ, ContDiffAt ℝ 3 f (a + t • w))
    (hg : ∀ t : ℝ, ContDiffAt ℝ 3 g (b + t • v))
    (h : LineQuad (fun t => f (a + t • w) - g (b + t • v))) :
    fderiv ℝ (hess f) a w w w = fderiv ℝ (hess g) b v v v := by
  have hzero := h.zero ((triple_line f a w hf).sub (triple_line g b v hg))
  simpa only [zero_smul,add_zero,sub_eq_zero] using hzero
end General

#print axioms third_of_quad
end EMKG.Full.Length
