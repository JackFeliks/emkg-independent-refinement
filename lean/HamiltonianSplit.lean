import FastGain
import FastProjectSpeed
import FastSpeed

/-! Fast/slow separation on actual lattice updates. The fast part is
projected from the numerical increment only. The comparison increment
is slow by its assumed reference speed bound. -/
noncomputable section
namespace EMKG.Full.Length
open Set
open scoped ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

open PositiveStep Relative
open Repair.Midpoint.Gauge (Shifts)

theorem fast_smul (k : ℝ) (z : Jet) : fast (k • z) = k • fast z := by
  simp only [fast,fastSide,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_zero]

theorem projected_size (z y : Jet) (k h M L : ℝ) (hk : 0 ≤ k)
    (lo : ‖z-fast z‖ ≤ M) (hi : |h| * ‖fast z‖ ≤ 4*M) (ref : ‖y‖ ≤ L) :
    ‖(fast (k • z), (0:Jet))‖ ≤ ‖k • (z,y)‖ ∧
    ‖k • (z,y) - (fast (k • z), (0:Jet))‖ ≤ max (4*M) L * k ∧
    |h| * ‖(fast (k • z), (0:Jet))‖ ≤ max (4*M) L * k := by
  have pm := (norm_nonneg _).trans lo
  have obs (w : Jet) : ‖(w,(0:Jet))‖ = ‖w‖ := by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg w)]
  rw [obs,fast_smul]
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left ((fast_norm z).trans (norm_fst_le (z,y))) (norm_nonneg _)
  · have eq : k • (z,y) - (k • fast z,(0:Jet)) = k • (z-fast z,y) := by
      exact Prod.ext (smul_sub k z (fast z)).symm (sub_zero _)
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk,mul_comm k]
    apply mul_le_mul_of_nonneg_right _ hk
    exact norm_prod_le_iff.mpr ⟨lo.trans ((show M ≤ 4*M by linarith).trans (le_max_left _ _)),
      ref.trans (le_max_right _ _)⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hk,mul_comm k,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hi.trans (le_max_left _ _)) hk

theorem chord_length {I : Type} [Fintype I] (T : Shifts I) (h : ℝ)
    (x u y v : Phase I) (i : I) (t : ℝ) :
    (chord (jetPair T h x u i) (jetPair T h y v i) t).1.1 = h := by
  simp only [chord,jetPair,slots_eq,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,
    sub_self,smul_zero,add_zero]

theorem hamiltonian_split (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L := by
  obtain ⟨M,hM,bound⟩ := fast_speed U κ e μ he
  intro L hL K W _ _
  obtain ⟨C,hC,third⟩ := cubic_gain U κ e μ K W
  refine ⟨max (4*M) L,C,le_max_of_le_right hL,hC,?_⟩
  intro I _ T h k x y u v d sh hh hk comm hx hy hu hv upd hvu ref i
  obtain ⟨a,step,ha⟩ := upd
  have vel := bound T h _ a sh hh comm (inside_mid T h U x y hx hy) ha
  obtain ⟨lo,hi⟩ := fast_observed T h a hM vel i
  obtain ⟨proj,slow,scale⟩ := projected_size _ _ k h M L hk lo hi (ref i)
  refine ⟨(fast (k • J T h i a),0),rfl,?_,?_,scale,?_⟩
  · rw [jetPair_step T h x y u v a d k i step hvu]
    exact proj
  · rw [jetPair_step T h x y u v a d k i step hvu]
    exact slow
  · intro t ht
    have mem : chord (jetPair T h x u i) (jetPair T h y v i) t ∈ U.S ×ˢ U.S :=
      chord_mem U.hv ⟨hx i,hu i⟩ ⟨hy i,hv i⟩ ht
    refine ⟨(third _ mem).1,?_⟩
    have est := (third _ mem).2 (k • J T h i a)
    rw [chord_length] at est
    exact est

#print axioms fast_smul
#print axioms projected_size
#print axioms chord_length
#print axioms hamiltonian_split
end EMKG.Full.Length
