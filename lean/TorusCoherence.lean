import MatrixSpectrum

/-! A canonical matrix spectrum. The matrix assigned to each state is
its normalized Fourier integral, independently of any comparison state. -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open Series
variable {α ι : Type} [Fintype α] {s : ℕ} {δ : ι → ι → ℝ}
  {a : α → α → Freq → ℂ} {f : α → α → Spatial → ℝ} {A : ℝ}

theorem kernel_coeff {p : Freq → ℂ} (h : Summable (fun n => ‖p n‖)) (n : Freq) :
    mFourierCoeff (kernel p) n = p n := by
  let L : C(Point,ℂ) →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : Freq => ℂ) 2 n).comp
    (synthesis.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousMap.toLp 2 μ ℂ))
  have eval (q : C(Point,ℂ)) : L q = mFourierCoeff q n :=
    (mFourierBasis_repr (q.toLp 2 μ ℂ) n).trans (mFourierCoeff_toLp q n)
  have on (j : Freq) : L (mFourier j) = (lp.single 2 j 1 : Ambient ℂ) n := by
    change (synthesis.symm (mFourierLp 2 j)) n = _
    have hj : synthesis.symm (mFourierLp 2 j) = (lp.single 2 j 1 : Ambient ℂ) := by
      exact (congrArg (fun q : Space => synthesis.symm q) (congrFun coe_mFourierBasis j).symm).trans
        (mFourierBasis.repr_self j)
    rw [hj]
  rw [← eval]
  have sm := L.hasSum (kernel_series h)
  refine sm.unique ?_
  have one : L (p n • mFourier n) = p n := by
    rw [map_smul,on,lp.single_apply_self,smul_eq_mul,mul_one]
  exact one ▸ hasSum_single n (f:=fun j => L (p j • mFourier j)) (fun j hj => by
    rw [map_smul,on,lp.single_apply_ne _ _ _ (Ne.symm hj),smul_zero])

def recover (f : α → α → Spatial → ℝ) (i j : α) (n : Freq) : ℂ :=
  mFourierCoeff (fun x : Point => (f i j (unwrap x) : ℂ)) n

theorem Realizes.recover (h : Realizes s f a A) : Torus.recover f = a := by
  funext i j n
  have eq : (fun x : Point => (f i j (unwrap x) : ℂ)) = ⇑(kernel (a i j)) :=
    funext fun x => ((kernel_unwrap (h.2.1 i j) x).trans (h.2.2 i j _)).symm
  rw [Torus.recover,eq,kernel_coeff (h.2.1 i j)]

theorem Realizes.unique {b : α → α → Freq → ℂ} {B : ℝ} {r : ℕ}
    (h : Realizes s f a A) (g : Realizes r f b B) : a = b :=
  h.recover.symm.trans g.recover

theorem coherent_spectrum {f : α → α → ι → Spatial → ℝ} (hs : 4 ≤ s)
    (hf : ∀ i j, Controlled s δ (f i j)) :
    ∃ A D, 0 ≤ A ∧ 0 ≤ D ∧ ∃ a : ι → α → α → Freq → ℂ,
      (∀ t, Realizes s (fun i j => f i j t) (a t) A) ∧
      (∀ t u, Cap s (op (a t) - op (a u)) (D * δ t u)) := by
  obtain ⟨B,D,hb,hd,pair⟩ := spectrum hs hf
  refine ⟨B,D,hb,hd,fun t => recover (fun i j => f i j t),?_,?_⟩
  · intro t
    obtain ⟨_,_,ht,_⟩ := pair t t
    dsimp only
    rw [ht.recover]
    exact ht
  · intro t u
    obtain ⟨_,_,ht,hu,h⟩ := pair t u
    dsimp only
    rw [ht.recover,hu.recover]
    exact h

#print axioms kernel_coeff
#print axioms Realizes.recover
#print axioms Realizes.unique
#print axioms coherent_spectrum

end EMKG.Uniform.Torus
