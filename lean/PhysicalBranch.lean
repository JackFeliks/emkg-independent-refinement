import Clearance
import Join
import CompactSlice
import ExactPath

/-! Conditional independent thresholds for the actual periodic grid. The
input family is tested only on the exact solution and on individual states.
There are no auxiliary or numerical trajectories in the input predicate. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {D : Type}

/-- Local tests at one cutoff. The same F, projection path, sampling map
and symmetrizer must pass all the tests simultaneously. -/
def Ready (κ e μ t H Q c C a A r : ℝ) (f : Fields) (K : Set D)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint) (n N m : ℕ) (k : ℝ) : Prop :=
  ∃ (E W : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
    (F : E → E) (M : E → Form E) (weak : E →ₗ[ℝ] W)
    (y : ℕ → E) (S : E →ₗ[ℝ] Phase (Grid n)),
    HasBallFP E ∧ Symbols F M weak y N k c C a A r ∧
    ProjectedLaw κ e μ t f F y N m k A ∧
    (∀ i p, ‖J (moves n) (spacing n) i (S p)‖ ≤ H*‖p‖) ∧
    (∀ j ≤ N, ∀ i, ‖J (moves n) (spacing n) i (S (y j)-samplePhase f n (j*k))‖ ≤ H*(m:ℝ)⁻¹) ∧
    (∀ j < N, ∀ w, ‖w-avg (y j) (y (j+1))‖ ≤ r →
      ∃ d ∈ K, ∃ (g : Fields) (s : ℝ), RegularFields g ∧ PeriodicFields g ∧
        EncodesSlice κ e μ t Z V R d g ∧ s ∈ Icc 0 t ∧ S w = samplePhase g n s ∧
        ∀ i, ‖J (moves n) (spacing n) i (S (F w) -
          samplePhase (asFields (euler (continuumFlux κ e μ g))) n s)‖ ≤ Q*(m:ℝ)⁻¹)

def Approximation (U : Region) (κ e μ : ℝ) (f : Fields) (n N : ℕ)
    (k ε : ℝ) (x₀ : Phase (Grid n)) : Prop :=
  ∃ x : ℕ → Phase (Grid n), x 0 = x₀ ∧
    (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
    (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
    ControlOnCells (moves n) (spacing n) k e ε N x (samplePhase f n)

variable [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem torus_branch (U : Region) (κ e μ t H Q B c C a A r : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hH : 0 ≤ H) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 ≤ a) (hA : 0 ≤ A) (hs : 0 < r)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f)
    (K : Set D) (kc : IsCompact K) (kv : Convex ℝ K)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (hz : ∀ p ∈ K ×ˢ slabBox t 1, ContDiffAt ℝ 1 Z p)
    (hd : ∀ p ∈ K ×ˢ slabBox t 1, Domain (Z p))
    (hv : ContDiffOn ℝ 1 V (K ×ˢ slabBox t 1))
    (hr : ∀ z ∈ Icc (-1:ℝ) 1 ×ˢ (K ×ˢ slabBox t 1), ContDiffAt ℝ 3 R z)
    (m₀ : ℕ) (η₀ δ₀ : ℝ) (pe : 0 < η₀) (pd : 0 < δ₀)
    (supply : ∀ (n N : ℕ) (k : ℝ), spacing n ≤ η₀ → 0 < k → k ≤ δ₀ →
      (N:ℝ)*k ≤ t → ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ (spacing n)^2 → (m:ℝ)⁻¹ ≤ k^2 →
      Ready κ e μ t H Q c C a A r f K Z V R n N m k) :
    ∃ η δ b : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ b ∧
    ∀ (n N : ℕ) (k : ℝ) (x₀ : Phase (Grid n)), spacing n ≤ η → 0 < k → k ≤ δ →
      (N:ℝ)*k ≤ t → observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
      Approximation U κ e μ f n N k (b*((spacing n)^2+k^2)) x₀ := by
  obtain ⟨L,P,hL,_,grid⟩ := compact_slice κ e μ t Q he hQ K kc kv Z V R hz hd hv hr
  obtain ⟨η₁,ρ,hη₁,hρ,buf⟩ := uniform_clearance U f hf pf t ui
  obtain ⟨Λ,hΛ,reg⟩ := regular_cells f hf pf t
  obtain ⟨η,δ,R₀,b,hη,hδ,_,hb,get⟩ :=
    joined_branch U κ e μ L P t ρ ((2*π)^3) H Λ B c C a A r
      hκ he hp ht hρ (by positivity) hH hΛ hB hc hC ha hA hs (split L hL)
  refine ⟨min η (min η₁ (min η₀ 1)),min δ δ₀,b,
    lt_min hη (lt_min hη₁ (lt_min pe zero_lt_one)),lt_min hδ pd,hb,?_⟩
  intro n N k x₀ sh hk sk time start
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have he₁ := sh.trans (min_le_right _ _)
  have he₀ := he₁.trans (min_le_right _ _)
  have one := he₀.trans (min_le_right _ _)
  obtain ⟨m,hm,pos,space,kt⟩ := choose_frequency hh hk m₀
  obtain ⟨E,W,_,_,_,_,F,M,weak,y,S,tfp,symb,path,bounded,proj,slices⟩ :=
    supply n N k (he₀.trans (min_le_left _ _)) hk (sk.trans (min_le_right _ _)) time m hm space kt
  have spec : Spectral F M weak y N k c C a A r :=
    ⟨symb,projected_consistency law hk time (Nat.zero_le m₀ |>.trans_lt hm) kt path⟩
  have sam : Sampling U (moves n) (spacing n) k H ρ Λ m N S y (samplePhase f n) := by
    refine ⟨pos,space,kt,bounded,proj,?_,reg n N k one hk time⟩
    intro j hj
    exact buf n _ (he₁.trans (min_le_left _ _))
      ⟨by positivity,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hk.le).trans time⟩
  have test : ∀ i < N, ∀ w, ‖w-avg (y i) (y (i+1))‖ ≤ r →
      SpatialTest (moves n) (spacing n) κ e μ L P S F w := by
    intro i hi w hw
    obtain ⟨d,hd',g,s,hg,pg,enc,st,sw,cut⟩ := slices i hi w hw
    exact grid d hd' g hg pg enc n s one st S F w sw
      (fun j => (cut j).trans (mul_le_mul_of_nonneg_left space hQ))
  obtain ⟨u,x,_,_,_,x0,step,nodes,cells⟩ :=
    get (moves n) (spacing n) k m N x₀ (samplePhase f n) F M weak y S hh
      (sh.trans (min_le_left _ _)) hk (sk.trans (min_le_left _ _)) (moves_commute n)
      (fp n) time (grid_volume n).le tfp spec sam start test
  exact ⟨x,x0,step,fun i hi => (nodes i hi).1,cells⟩

#print axioms torus_branch
end EMKG.Full.PositiveStep
