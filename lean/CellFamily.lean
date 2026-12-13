import PhysicalInversion
import TimeCapGap
import StageCap
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open scoped ContDiff
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

open GravityEquation (state)
open Set

structure Cell (T : ℝ) where
  n : ℕ
  t : ℝ
  k : ℝ
  hn : 0 < (n:ℝ)
  ht : 0 ≤ t
  hk : 0 < k
  hT : t+k ≤ T

variable {T : ℝ}

def Cell.mid (c : Cell T) := c.t+c.k/2
theorem Cell.center (c : Cell T) : c.mid ∈ Icc 0 T := by
  unfold mid
  constructor <;> linarith [c.ht,c.hk,c.hT]

def Cell.z (c : Cell T) (b : Module.Basis α ℝ State) (s : ℕ) (f : Fields) :=
  avg (projectedPath b s c.n f c.t) (projectedPath b s c.n f (c.t+c.k))

def Cell.cost (c : Cell T) := (c.n:ℝ)⁻¹ + c.k^2

open Classical in
def pairGap (x y : Cell T × Bool) : ℝ := if x.1 = y.1 then x.1.cost else 1

def pairData (b : Module.Basis α ℝ State) (s : ℕ) (f : Fields) (x : Cell T × Bool) :=
  if x.2 then profile s (x.1.z b s f)
  else stateSpectrum b (fun y => state f (x.1.mid,y))

def pairState (b : Module.Basis α ℝ State) (s : ℕ) (f : Fields) (x : Cell T × Bool) :=
  if x.2 then poly b s (x.1.z b s f) else (fun y => state f (x.1.mid,y))

theorem pair_synthesis (b : Module.Basis α ℝ State) (s : ℕ) (f : Fields)
    (hf : RegularFields f) (pf : PeriodicFields f) (x : Cell T × Bool) :
    pairState b s f x = readState b (pairData b s f x) := by
  rcases x with ⟨c,_|_⟩
  · have inv := slab_state_cap b 5 T (state f) (GravityEquation.state_regular f hf)
      (GravityEquation.state_periodic f hf pf)
    obtain ⟨_,_,cap⟩ := inv
    let u := fun y => state f (c.mid,y)
    have h := state_inversion b u (slice_smooth f hf _).continuous (slice_wrap f hf pf _)
      (cap c.mid c.center)
    funext y
    change u y = readState b (stateSpectrum b u) y
    have eq (i : α) : synth (fun d => stateSpectrum b u d i) y = ↑(b.coord i (u y)) :=
      (h i y).tsum_eq
    simp only [readState,eq,Complex.ofReal_re]
    exact (b.sum_repr _).symm
  · rfl

theorem pair_size (b : Module.Basis α ℝ State) (s : ℕ) (T : ℝ) (f : Fields)
    (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Cell T × Bool, Cap (s+1) (pairData b s f x) B := by
  obtain ⟨B,hB,g⟩ := slab_state_cap b (s+1) T (state f) (GravityEquation.state_regular f hf)
    (GravityEquation.state_periodic f hf pf)
  refine ⟨B,hB,?_⟩
  rintro ⟨c,_|_⟩
  · exact g c.mid c.center
  · let y := projectedPath b (s+1) c.n f
    have bd (t : ℝ) (ht : t ∈ Icc 0 T) : ‖y t‖ ≤ B :=
      tapered_project_bound b (s+1) c.n _ (g t ht)
    have eq : c.z b s f = weaken α c.n (avg (y c.t) (y (c.t+c.k))) := by
      simp only [Cell.z,avg,y,map_smul,map_add,projectedPath_weaken]
    change Cap (s+1) (profile s (c.z b s f)) B
    rw [eq,profile_weaken]
    apply (profile_bound _ _).mono
    rw [avg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [norm_add_le (y c.t) (y (c.t+c.k)),bd c.t ⟨c.ht,by linarith [c.hT,c.hk]⟩,
      bd (c.t+c.k) ⟨by linarith [c.ht,c.hk],c.hT⟩]

theorem pair_control (b : Module.Basis α ℝ State) (s : ℕ) (T : ℝ) (f : Fields)
    (hf : RegularFields f) (pf : PeriodicFields f) (hs : 4 ≤ s) :
    Variation.VC (s+1) (pairGap (T:=T)) (pairState b s f) := by
  classical
  obtain ⟨B,hB,bd⟩ := pair_size b s T f hf pf
  obtain ⟨L,hL,h⟩ := projected_gap b s T f hf pf
  let D := max L (B+B)
  have pd : 0 ≤ D := hL.trans (le_max_left _ _)
  have diff (x y : Cell T × Bool) :
      Cap (s+1) (pairData b s f x - pairData b s f y) (D * pairGap x y) := by
    unfold pairGap
    split
    next eq =>
      rcases x with ⟨c,i⟩
      rcases y with ⟨r,j⟩
      change c = r at eq
      subst r
      have pc : 0 ≤ c.cost := by unfold Cell.cost; positivity
      have z := (h c.n c.hn c.t c.k c.ht c.hk c.hT).mono
        (mul_le_mul_of_nonneg_right (show L ≤ D from le_max_left _ _) pc)
      cases i <;> cases j
      · rw [sub_self]; exact (cap_zero _).mono (mul_nonneg pd pc)
      · rw [← neg_sub]; exact z.neg
      · exact z
      · rw [sub_self]; exact (cap_zero _).mono (mul_nonneg pd pc)
    next =>
      rw [mul_one]
      exact ((bd x).sub (bd y)).mono (le_max_right _ _)
  have ch := real_control (show 4 ≤ s+1 by omega) hB pd bd diff
  intro L'
  simp only [pair_synthesis b s f hf pf,readState,map_sum,map_smul,smul_eq_mul]
  exact .sum (fun i => (ch i).mul (.const _) (by omega)) (by omega)

#print axioms pair_synthesis
#print axioms pair_size
#print axioms pair_control
end Family
end EMKG.Uniform.Torus
