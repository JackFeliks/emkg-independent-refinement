import ChooseRate
import WaveShift

/-! Strengthen ChooseRate with a uniform bound on the one-cell increments
of the full comparison jet at all midpoints. The bound is derived before
the policy is chosen. Independent smallness thresholds are preserved. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Repair.Midpoint (mid)
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {α : Type} [Fintype α]

def EdgeChoiceRate (U : Region) (κ e μ t B : ℝ) (f : Fields) : Prop :=
  ∃ η δ b ρ L C : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ b ∧ 0 < ρ ∧ 0 ≤ L ∧ 0 ≤ C ∧
  ∀ (n N : ℕ) (k : ℝ) (x₀ : Phase (Grid n)), spacing n ≤ η → 0 < k → k ≤ δ →
    (N:ℝ)*k ≤ t → observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
    ∃ v : ℕ → Phase (Grid n),
    (∀ i ≤ N, BufferAt U (moves n) (spacing n) (v i) ρ) ∧
    (∀ i < N, ∀ j, ‖J (moves n) (spacing n) j (v (i+1)-v i)‖ ≤ k*L) ∧
    (∀ i < N, ∀ j x, ‖J (moves n) (spacing n) (moves n j x) (mid (v i) (v (i+1))) -
      J (moves n) (spacing n) x (mid (v i) (v (i+1)))‖ ≤ C*spacing n) ∧
    ∀ p : ℕ → Phase (Grid n) → Phase (Grid n), Selector.Legal (moves n) (spacing n) U κ e μ k p →
    ∃ x : ℕ → Phase (Grid n), x 0 = x₀ ∧
      (∀ i < N, x (i+1) = p i (x i)) ∧
      (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
      (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
      (∀ i ≤ N, observedRms (moves n) (spacing n) (x i - v i) ≤ b * (spacing n)^2) ∧
      ControlOnCells (moves n) (spacing n) k e (b*((spacing n)^2+k^2)) N x (samplePhase f n)

theorem edge_choice_actual_limit (b : Module.Basis α ℝ State) (s : ℕ) (U : Region)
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
    EdgeChoiceRate U κ e μ t B f := by
  obtain ⟨D,W,d,_,_,r,_,_,_,hr,_,_,_,ref⟩ := a.reference b ord hf pf hκ law
  obtain ⟨C,hC,edge⟩ := Selector.band_edges b s ord d
  obtain ⟨H,_,ph,_,bound,proj,_⟩ := Family.observation_bounds b κ e μ t s d ord hκ f hf pf
  have hH := zero_le_one.trans ph
  obtain ⟨δ₀,R,_,hδ₀,hR,_,solve⟩ := a.solve b ord hf pf hκ law
  obtain ⟨δ₃,hδ₃,small₃⟩ := close_window hR hr
  obtain ⟨L,P,ε,m₀,hL,hε,stages⟩ := test R hR
  obtain ⟨η₁,ρ,hη₁,hρ,clear⟩ := uniform_clearance U f hf pf t ui
  obtain ⟨Λ,hΛ,reg⟩ := regular_cells f hf pf t
  let J₀ := H*R+H
  have hj : 0 ≤ J₀ := by unfold J₀; positivity
  obtain ⟨δ₁,hδ₁,small⟩ := close_window hj hρ
  obtain ⟨η,δ₂,Z,hη,hδ₂,hZ,spaceSolve⟩ :=
    choose_independent U κ e μ L ((B+H)^2) (P^2) t ρ ((2*π)^3) (J₀+Λ)
      hκ he hp ht (sq_nonneg _) (sq_nonneg _) hρ (by positivity) (add_nonneg hj hΛ) (split L hL)
  refine ⟨min η (min η₁ 1),min (min (min ε δ₀) (min δ₁ δ₂)) δ₃,Z,ρ,L,C,
    lt_min hη (lt_min hη₁ zero_lt_one),lt_min (lt_min (lt_min hε hδ₀) (lt_min hδ₁ hδ₂)) hδ₃,hZ,hρ,hL,hC,?_⟩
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
  obtain ⟨sk₁,sk₂⟩ := le_min_iff.mp (le_min_iff.mp sk).1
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
  have compare (i : ℕ) (hi : i < N) :=
    sampled_step (steps i hi) (stages N k hk (le_min_iff.mp sk₁).1 time m hm kt _
      ⟨u,u0,steps,valid,close,i,hi,rfl⟩ n one space (okMid i hi))
  refine ⟨fun i => S (u i),buf,?_,?_,?_⟩
  · intro i hi j
    obtain ⟨d,_,eqd,_,_,cap,_⟩ := compare i hi
    rw [eqd,map_smul,norm_smul,Real.norm_of_nonneg hk.le]
    exact mul_le_mul_of_nonneg_left (cap j) hk.le
  · intro i hi j x
    have hu : avg (u i) (u (i+1)) ∈ D m := by
      have near := (avg_near_path hi close).trans (small₃ k hk (le_min_iff.mp sk).2)
      simpa only [add_sub_cancel] using (ref pos hk time kt).strong i hi _ near
    have edge₀ := edge m n _ hu j x
    rw [avg,map_smul,map_add] at edge₀
    exact edge₀
  intro policy legal
  obtain ⟨x,x0,sel,run,inside,cells'⟩ := spaceSolve (moves n) (spacing n) k N x₀ (fun i => S (u i))
    (samplePhase f n) hh (le_min_iff.mp sh).1 hk.le (le_min_iff.mp sk₂).2 (moves_commute n)
    (fp n) time (grid_volume n).le buf start
    compare
    (fun i hi => (nodes i hi).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hΛ) (sq_nonneg k))) cells policy legal
  exact ⟨x,x0,sel,run,fun i hi => (inside i hi).1,fun i hi => (inside i hi).2,cells'⟩

open Family

theorem edge_choice_direct_limit (b : Module.Basis α ℝ State) (s : ℕ) (U : Region)
    (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f)
    (length : ∀ R : ℝ, 0 ≤ R → ∃ (P δ : ℝ) (m₀ : ℕ), 0 ≤ P ∧ 0 < δ ∧
      ∀ (N : ℕ) (k : ℝ), 0 < k → k ≤ δ → (N:ℝ)*k ≤ t →
      ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ k^2 → ∀ w, Reached b s κ e μ f R k N m w →
      ResidualBound κ e μ t P (GravityEquation.fields (freeze (poly b (s+2) w)))) :
    EdgeChoiceRate U κ e μ t B f := by
  apply edge_choice_actual_limit b s U κ e μ t B hκ he hp ht hB ord split fp f hf pf ui law a
  intro R hR
  obtain ⟨D,W,d,_,_,r,_,_,_,hr,_,_,_,ref⟩ := a.reference b ord hf pf hκ law
  obtain ⟨_,Q,_,hQ,_,_,stages⟩ := observation_bounds b κ e μ t s d ord hκ f hf pf
  obtain ⟨V,hV,speed⟩ := direct_speed b κ e μ s d ord hκ
  obtain ⟨L,hL,read⟩ := band_readout b s ord κ U d
  obtain ⟨P,δ,m₀,hP,hδ,tests⟩ := length R hR
  obtain ⟨δ₁,hδ₁,small⟩ := close_window hR hr
  refine ⟨L+V+Q,2*P+Q,min δ δ₁,m₀,by positivity,lt_min hδ hδ₁,?_⟩
  intro N k hk sk time m hm kt w stage n one space inside
  have pm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le m₀).trans_lt hm
  have length₀ := tests N k hk (le_min_iff.mp sk).1 time m hm kt w stage
  obtain ⟨x,_,_,valid,close,i,hi,rfl⟩ := stage
  have hw := (valid.2 i hi).1
  have hd : avg (x i) (x (i+1)) ∈ D m := by
    have near := (avg_near_path hi close).trans (small k hk (le_min_iff.mp sk).2)
    simpa only [add_sub_cancel] using (ref pm hk time kt).strong i hi _ near
  obtain ⟨_,⟨p⟩⟩ := d.build κ e μ
  exact direct_test b κ e μ t L P Q V s n m _ hκ he hL hP hQ hV
    ((mul_nonneg (Nat.cast_nonneg _) hk.le).trans time) one space hw
    (p.chart.pos (ix _ hd)) (p.chart.lapse (ix _ hd)) (read m n _ hd inside)
    length₀ (stages n m pm _ hw hd) (speed n m _ hw hd)

theorem edge_choice_near_flat_rate (b : Module.Basis α ℝ State) (s : ℕ) (U : Region)
    (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f) :
    EdgeChoiceRate U κ e μ t B f := by
  apply edge_choice_direct_limit b s U κ e μ t B hκ he hp ht hB ord split fp f hf pf ui law a
  obtain ⟨P,hP,length⟩ := near_flat_length b s κ e μ t hκ ord f hf pf law a
  intro R hR
  obtain ⟨δ,hδ,h⟩ := length R hR
  exact ⟨P,δ,0,hP,hδ,h⟩

theorem edge_choice_independent_rate (s : ℕ) (U : Region) (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f) :
    EdgeChoiceRate U κ e μ t B f :=
  edge_choice_near_flat_rate (Module.finBasis ℝ State) s U κ e μ t B hκ he hp ht hB ord
    (Length.hamiltonian_split U κ e μ he) lattice_fixed_point f hf pf ui law a

theorem edge_choice_solution_rate (s : ℕ) (κ e μ T : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (ord : 4 ≤ s)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f)
    (law : ContinuumLaw κ e μ T f) (a : Family.NearFlat s T f)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ U : Region, (∀ X ∈ U.chart, (Physical.q X).PosDef) ∧ (∀ X ∈ U.chart, Timelike X) ∧
       InChart U f T ∧ EdgeChoiceRate U κ e μ T B f := by
  obtain ⟨U,hp,ht,ui⟩ := Length.auto_chart ord hf pf a
  exact ⟨U,hp,ht,ui,edge_choice_independent_rate s U κ e μ T B hκ he hp ht hB ord f hf pf ui law a⟩

#print axioms edge_choice_solution_rate

end EMKG.Full.PositiveStep

