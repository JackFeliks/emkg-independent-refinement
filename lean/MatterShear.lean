import PhysicalFlux
import Antisymmetric
import HighHessian

/-! The continuum matter principal form in three magnetic coordinates.
We restrict the actual Hamiltonian in two directions and differentiate,
retaining the potential term in the charged derivative. -/
noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem line (a b : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a + s • b) b t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const b).const_add a

private theorem first (f : E → ℝ) (x u : E) (h : ContDiffAt ℝ 3 f x) :
    HasDerivAt (fun s : ℝ => f (x+s • u)) (grad f x u) 0 := by
  have hh : ContDiffAt ℝ 3 f ((fun s : ℝ => x+s • u) 0) := by simpa
  have hd := (hh.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (line x u 0)
  simpa only [zero_smul,add_zero,grad,Function.comp_def] using hd

private theorem second (f : E → ℝ) (x u v : E) (h : ContDiffAt ℝ 3 f x) :
    HasDerivAt (fun t : ℝ => grad f (x+t • u) v) (hess f x u v) 0 := by
  have hg : ContDiffAt ℝ 2 (grad f) x := h.fderiv_right (by norm_num)
  have hh : ContDiffAt ℝ 2 (grad f) ((fun s : ℝ => x+s • u) 0) := by simpa
  have hd := ((hh.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    0 (line x u 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
  simpa only [Function.comp_apply, zero_smul,add_zero,map_zero,hess] using hd

theorem mixed (f : E → ℝ) (g : F → ℝ) (x u v : E) (y a b : F) (c : ℝ)
    (hf : ∀ t : ℝ, ContDiffAt ℝ 3 f (x+t • u))
    (hg : ∀ t : ℝ, ContDiffAt ℝ 3 g (y+t • a))
    (eq : ∀ t s : ℝ, f (x+t • u+s • v) = c + g (y+t • a+s • b)) :
    hess f x u v = hess g y a b := by
  have e : (fun t : ℝ => grad f (x+t • u) v) = (fun t : ℝ => grad g (y+t • a) b) := by
    funext t
    have d := first f _ v (hf t)
    rw [show (fun s : ℝ => f (x+t • u+s • v)) = (fun s : ℝ => c + g (y+t • a+s • b))
      from funext (eq t)] at d
    exact d.unique ((first g _ b (hg t)).const_add c)
  have d := second f x u v (by simpa using hf 0)
  rw [e] at d
  exact d.unique (second g y a b (by simpa using hg 0))

end

abbrev Vec := Axis → ℝ
abbrev Fast := Plane × (Axis → Plane) × Vec × Vec
abbrev Input := Vec × Fast

/-- B₁₂, B₂₀, B₀₁ in cyclic order. -/
def skewB (b : Vec) : Axis → Axis → ℝ :=
  ![![0, b 2, -b 1], ![-b 2, 0, b 0], ![b 1, -b 0, 0]]

theorem skewB_add (b : Vec) (i j : Axis) : skewB b i j + skewB b j i = 0 := by
  fin_cases i <;> fin_cases j <;> simp [skewB]

def shear (e : ℝ) (φ : Plane) (x : Input) : Fast :=
  (x.2.1,fun i => chargedD e (x.1 i) φ (x.2.2.1 i),x.2.2.2)

def raw (x : Input) : OJet :=
  (0,(0,x.2.1),(x.1,x.2.2.2.1),(0,x.2.2.1),skewB x.2.2.2.2)

def fast (v : Fast) := raw (0,v)

def liftJet (j : OJet) : Jet :=
  let s : MatterLift.Signed := (j.2.2.1,(fun _ => j.2.1.1,j.2.2.2.1.2),j.2.2.2.2)
  (0,j.1,j.2.1,s,s)

def embed (x : Fast) := liftJet (fast x)

theorem high (x : Fast) : High (embed x) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem skew (x : Fast) : Skew (embed x) := ⟨skewB_add _,skewB_add _⟩

def constantPart (κ : ℝ) (j : OJet) :=
  kinetic κ j.1.1 j.1.2.1 + curvature κ j.1.1 j.1.2.2.1 +
  transport j.1.1 j.1.2.1 j.1.2.2.1 + driver κ j.1.1 j.1.2.1 j.1.2.2.1

theorem frozen_density (κ e μ : ℝ) (j : OJet) (x : Input) (y : Fast) (t s : ℝ) :
    continuumDensity κ e μ (j+t • raw x+s • fast y) =
      constantPart κ j +
      mat e μ (liftJet j+t • embed (shear e j.2.1.1 x)+s • embed y) := by
  have ch (a b : ℝ) (φ d w v : Plane) :
      chargedD e (a+t*b) φ (d+t • w+s • v) =
        chargedD e a φ (d+t • chargedD e b φ w+s • v) := by
    ext <;> simp [chargedD] <;> ring
  simp only [continuumDensity,constantPart,mat,MatterLift.localEnergy,embed,liftJet,fast,raw,
    shear,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,neg_zero,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,
    mul_zero, smul_eq_mul]
  have half (a : ℝ) : (a+a)/2 = a := by ring
  simp only [half,MatterLift.orientedEnergy,charged_zero,magnetic_zero,ch,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]

#print axioms mixed
#print axioms frozen_density
#print axioms skewB_add
end EMKG.Full.MatterSymbol

