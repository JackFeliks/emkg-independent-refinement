import NearFlatLimit

/-! Transfer from the actual auxiliary solution. Only its realized stages
enter the local test. No test on an ambient ball is required. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {α : Type} [Fintype α]

def Reached (b : Module.Basis α ℝ State) (s : ℕ) (κ e μ : ℝ)
    (f : Fields) (R k : ℝ) (N m : ℕ) (w : Family.SpaceN α m) : Prop :=
  let y := Family.exactNodes b s m f k
  ∃ x : ℕ → Family.SpaceN α m, x 0 = y 0 ∧ Family.Evolves b s κ e μ k N x ∧
    Family.Preserved b s κ e μ N x ∧ (∀ i ≤ N, ‖x i-y i‖ ≤ R*k^2) ∧
    ∃ i < N, w = avg (x i) (x (i+1))

theorem actual_limit (b : Module.Basis α ℝ State) (s : ℕ) (U : Region)
    (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f)
    (test : ∀ R : ℝ, 0 ≤ R → ∃ (L P δ : ℝ) (m₀ : ℕ), 0 ≤ L ∧ 0 < δ ∧
      ∀ (N : ℕ) (k : ℝ), 0 < k → k ≤ δ → (N:ℝ)*k ≤ t →
      ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ k^2 → ∀ w, Reached b s κ e μ f R k N m w →
      ∀ n, spacing n ≤ 1 → (m:ℝ)⁻¹ ≤ (spacing n)^2 →
      Inside (moves n) (spacing n) U (Family.samplePoly b (s+2) n w) →
      SpatialTest (moves n) (spacing n) κ e μ L P (Family.samplePoly b (s+2) n)
        (Family.flow b κ e μ (s+2)) w) :
    Rate U κ e μ t B f := by
  obtain ⟨D,W,d,_,_,_,_,_,_,_,_,_,_,_⟩ := a.reference b ord hf pf hκ law
  obtain ⟨H,_,ph,_,bound,proj,_⟩ := Family.observation_bounds b κ e μ t s d ord hκ f hf pf
  have hH := zero_le_one.trans ph
  obtain ⟨δ₀,R,_,hδ₀,hR,_,solve⟩ := a.solve b ord hf pf hκ law
  obtain ⟨L,P,ε,m₀,hL,hε,stages⟩ := test R hR
  obtain ⟨η₁,ρ,hη₁,hρ,clear⟩ := uniform_clearance U f hf pf t ui
  obtain ⟨Λ,hΛ,reg⟩ := regular_cells f hf pf t
  let J₀ := H*R+H
  have hj : 0 ≤ J₀ := by unfold J₀; positivity
  obtain ⟨δ₁,hδ₁,small⟩ := close_window hj hρ
  obtain ⟨η,δ₂,Z,hη,hδ₂,hZ,spaceSolve⟩ :=
    independent_branch U κ e μ L ((B+H)^2) (P^2) t ρ ((2*π)^3) (J₀+Λ)
      hκ he hp ht (sq_nonneg _) (sq_nonneg _) hρ (by positivity) (add_nonneg hj hΛ) (split L hL)
  refine ⟨min η (min η₁ 1),min (min ε δ₀) (min δ₁ δ₂),Z,
    lt_min hη (lt_min hη₁ zero_lt_one),lt_min (lt_min hε hδ₀) (lt_min hδ₁ hδ₂),hZ,?_⟩
  intro n N k x₀ sh hk sk time init
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have he₁ := sh.trans (min_le_right _ _)
  have one := he₁.trans (min_le_right _ _)
  obtain ⟨m,hm,pos,space,kt⟩ := choose_frequency hh hk m₀
  let S := Family.samplePoly b (s+2) n (m:=m)
  let y := Family.exactNodes b s m f k
  have sam : Sampling U (moves n) (spacing n) k H ρ Λ m N S y (samplePhase f n) := by
    refine ⟨pos,space,kt,bound m n,?_,?_,reg n N k one hk time⟩
    · intro j hj i
      unfold S y
      rw [Family.sample_node_tail b s n m f hf]
      exact proj n m pos _ ⟨by positivity,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hk.le).trans time⟩ i
    · intro j hj
      exact clear n _ (he₁.trans (min_le_left _ _))
        ⟨by positivity,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hk.le).trans time⟩
  obtain ⟨sk₁,sk₂⟩ := le_min_iff.mp sk
  obtain ⟨u,u0,steps,close,valid,_,_⟩ := solve pos hk (le_min_iff.mp sk₁).2 time kt (grid_hasBallFP fp _)
  have size := small k hk (le_min_iff.mp sk₂).1
  have point := sample_error sam hH close
  have buf (i : ℕ) (hi : i ≤ N) : BufferAt U (moves n) (spacing n) (S (u i)) ρ :=
    move_buffer (sam.clearance i hi) (fun j => (point i hi j).trans size)
  have ok (i : ℕ) (hi : i ≤ N) : Inside (moves n) (spacing n) U (S (u i)) :=
    fun j => buf i hi j _ (by simpa using hρ.le)
  have okMid (i : ℕ) (hi : i < N) : Inside (moves n) (spacing n) U (S (avg (u i) (u (i+1)))) := by
    rw [avg,map_smul,map_add]
    exact inside_mid _ _ _ _ _ (ok _ hi) (ok i hi.le)
  have nodes (i : ℕ) (hi : i ≤ N) :
      observedRms (moves n) (spacing n) (S (u i) - samplePhase f n (i*k)) ≤ J₀*k^2 :=
    point_to_rms (by positivity) (point i hi)
  have cells := cell_error (u:=fun i => S (u i)) hk.le hΛ sam.regular nodes
  have start : defectSq (moves n) (spacing n) (x₀-S (u 0)) ≤
      (B+H)^2*(Fintype.card (Grid n):ℝ)*((spacing n)^2)^2 := by
    rw [u0]
    refine start_budget hB hH init ?_
    intro i
    have d₀ := sam.projected 0 (Nat.zero_le _) i
    rw [Nat.cast_zero,zero_mul] at d₀
    exact d₀.trans (mul_le_mul_of_nonneg_left sam.space hH)
  obtain ⟨x,x0,run,inside,cells'⟩ := spaceSolve (moves n) (spacing n) k N x₀ (fun i => S (u i))
    (samplePhase f n) hh (le_min_iff.mp sh).1 hk.le (le_min_iff.mp sk₂).2 (moves_commute n)
    (fp n) time (grid_volume n).le buf start
    (fun i hi => sampled_step (steps i hi) (stages N k hk (le_min_iff.mp sk₁).1 time m hm kt _
      ⟨u,u0,steps,valid,close,i,hi,rfl⟩ n one space (okMid i hi)))
    (fun i hi => (nodes i hi).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hΛ) (sq_nonneg k))) cells
  exact ⟨x,x0,run,fun i hi => (inside i hi).1,cells'⟩

#print axioms Reached
#print axioms actual_limit
end EMKG.Full.PositiveStep
