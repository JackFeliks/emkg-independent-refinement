import UCBase

/-! Compact-uniform derivative bounds under elementary operations. -/
noncomputable section
namespace EMKG.Full.Length
open Set
open scoped ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {f : ι → E → F} {g : ι → E → G}

theorem UC.fixed (n : ℕ) {φ : E → F} (h : ContDiff ℝ ∞ φ) :
    UC n (fun _ : ι => φ) := by
  refine ⟨fun _ => h, ?_⟩
  intro K hc j _
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (contDiff_infty.mp h j).continuous_iteratedFDeriv'.continuousOn
  exact ⟨max B 0,le_max_right _ _,fun _ x hx => (hB x hx).trans (le_max_left _ _)⟩

theorem UC.clm (u : UC n f) (L : F →L[ℝ] G) :
    UC n (fun a x => L (f a x)) := by
  refine ⟨fun a => L.contDiff.comp (u.smooth a),?_⟩
  intro K hc j hj
  obtain ⟨B,hB,b⟩ := u.bound K hc j hj
  refine ⟨‖L‖*B,by positivity,fun a x hx => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left (n:=j) (x:=x)
    (contDiff_infty.mp (u.smooth a) j).contDiffAt le_rfl).trans
    (mul_le_mul_of_nonneg_left (b a x hx) (norm_nonneg _))

theorem UC.add {h : ι → E → F} (u : UC n f) (v : UC n h) :
    UC n (fun a x => f a x + h a x) := by
  refine ⟨fun a => (u.smooth a).add (v.smooth a),?_⟩
  intro K hc j hj
  obtain ⟨B,hB,b⟩ := u.bound K hc j hj
  obtain ⟨C,hC,c⟩ := v.bound K hc j hj
  refine ⟨B+C,by positivity,fun a x hx => ?_⟩
  change ‖iteratedFDeriv ℝ j (f a+h a) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (contDiff_infty.mp (u.smooth a) j).contDiffAt
    (contDiff_infty.mp (v.smooth a) j).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (b a x hx) (c a x hx))

theorem UC.neg (u : UC n f) : UC n (fun a x => -f a x) :=
  u.clm (-ContinuousLinearMap.id ℝ F)

theorem UC.sub {h : ι → E → F} (u : UC n f) (v : UC n h) :
    UC n (fun a x => f a x - h a x) := by
  simpa only [sub_eq_add_neg] using u.add v.neg

theorem UC.smul (u : UC n f) (c : ℝ) : UC n (fun a x => c • f a x) :=
  u.clm (c • ContinuousLinearMap.id ℝ F)

theorem UC.pair (u : UC n f) (v : UC n g) :
    UC n (fun a x => (f a x, g a x)) := by
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using
    (u.clm (ContinuousLinearMap.inl ℝ F G)).add (v.clm (ContinuousLinearMap.inr ℝ F G))

theorem UC.fst {h : ι → E → F × G} (u : UC n h) :
    UC n (fun a x => (h a x).1) := u.clm (ContinuousLinearMap.fst ℝ F G)

theorem UC.snd {h : ι → E → F × G} (u : UC n h) :
    UC n (fun a x => (h a x).2) := u.clm (ContinuousLinearMap.snd ℝ F G)

theorem UC.der (u : UC (n+1) f) : UC n (fun a => fderiv ℝ (f a)) := by
  refine ⟨fun a => (u.smooth a).fderiv_right (by simp),?_⟩
  intro K hc j hj
  obtain ⟨B,hB,b⟩ := u.bound K hc (j+1) (Nat.succ_le_succ hj)
  refine ⟨B,hB,fun a x hx => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact b a x hx

theorem UC.diff (u : UC (n+1) f) (v : E) :
    UC n (fun a x => fderiv ℝ (f a) x v) :=
  u.der.clm (ContinuousLinearMap.apply ℝ F v)

variable {β : Type} [Fintype β]

theorem UC.eval {h : ι → E → β → F} (u : UC n h) (i : β) :
    UC n (fun a x => h a x i) :=
  u.clm (ContinuousLinearMap.proj i)

theorem UC.sum (h : β → ι → E → F) (u : ∀ i, UC n (h i)) :
    UC n (fun a x => ∑ i, h i a x) := by
  classical
  suffices ∀ S : Finset β, UC n (fun a x => ∑ i ∈ S, h i a x) from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact UC.fixed _ contDiff_const
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (u i).add ih

theorem UC.pi (h : β → ι → E → F) (u : ∀ i, UC n (h i)) :
    UC n (fun a x i => h i a x) := by
  classical
  let g (i : β) (a : ι) (x : E) : β → F := Pi.single i (h i a x)
  have hg (i : β) : UC n (g i) := (u i).clm (ContinuousLinearMap.single ℝ (fun _ => F) i)
  have eq (a : ι) (x : E) : ∑ i, g i a x = fun i => h i a x :=
    Finset.univ_sum_single (fun i => h i a x)
  simpa only [eq] using UC.sum g hg

#print axioms UC.sum
#print axioms UC.pi
#print axioms UC.fixed
#print axioms UC.clm
#print axioms UC.add
#print axioms UC.neg
#print axioms UC.sub
#print axioms UC.smul
#print axioms UC.pair
#print axioms UC.fst
#print axioms UC.snd
#print axioms UC.der
#print axioms UC.diff
#print axioms UC.eval
end EMKG.Full.Length
