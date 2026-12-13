import RegNodeSlope
import RegNodes
import RegRefMixed
import RegRefSpec
import RegRefTest

/-! The auxiliary band simultaneously resolves h³ and k². The physical
meshes remain independent. Arbitrary exact prefixes are tested using
the same policy argument as in the original comparison theorem. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Repair.Midpoint (mid)
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {α : Type} [Fintype α]

theorem reg_ref_actual (b : Module.Basis α ℝ State) (s : ℕ) (U : Region)
    (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f)
    (test : ∀ R : ℝ, 0 ≤ R → ∃ (L P W δ : ℝ) (m₀ : ℕ), 0 ≤ L ∧ 0 ≤ W ∧ 0 < δ ∧
      ∀ (N : ℕ) (k : ℝ), 0 < k → k ≤ δ → (N:ℝ)*k ≤ t →
      ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ k^2 → ∀ w, Reached b s κ e μ f R k N m w →
      ∀ n, spacing n ≤ 1 → (m:ℝ)⁻¹ ≤ (spacing n)^2 → (m:ℝ)⁻¹ ≤ (spacing n)^3 →
      Inside (moves n) (spacing n) U (Family.samplePoly b (s+2) n w) →
      SpatialTest (moves n) (spacing n) κ e μ L P (Family.samplePoly b (s+2) n)
        (Family.flow b κ e μ (s+2)) w ∧
      CubicTest n κ e μ W (Family.samplePoly b (s+2) n) (Family.flow b κ e μ (s+2)) w) :
    RegRefRate U κ e μ t B f := by
  obtain ⟨D,W,d,_,_,r,_,_,_,hr,_,_,_,ref⟩ := a.reference b ord hf pf hκ law
  obtain ⟨C,hC,edge⟩ := Selector.band_edges b s ord d
  obtain ⟨M,hM,mixed⟩ := Selector.mixed_band_edges b s ord d
  obtain ⟨H,_,ph,_,bound,proj,_⟩ := Family.observation_bounds b κ e μ t s d ord hκ f hf pf
  have hH := zero_le_one.trans ph
  obtain ⟨δ₀,R,_,hδ₀,hR,_,solve⟩ := a.solve b ord hf pf hκ law
  obtain ⟨Y,hY,slope⟩ := Selector.node_slope b s ord R H hR hH
  obtain ⟨I,hI,first⟩ := Selector.node_band_edges b s ord f hf pf t R δ₀ hR
  obtain ⟨δ₃,hδ₃,small₃⟩ := close_window hR hr
  obtain ⟨L,P,G,ε,m₀,hL,hG,hε,stages⟩ := test R hR
  obtain ⟨η₁,ρ,hη₁,hρ,clear⟩ := uniform_clearance U f hf pf t ui
  obtain ⟨Λ,hΛ,reg⟩ := regular_cells f hf pf t
  let J₀ := H*R+H
  have hj : 0 ≤ J₀ := by unfold J₀; positivity
  obtain ⟨δ₁,hδ₁,small⟩ := close_window hj hρ
  obtain ⟨η,δ₂,Z,hη,hδ₂,hZ,spaceSolve⟩ :=
    choose_independent U κ e μ L ((B+H)^2) (P^2) t ρ ((2*π)^3) (J₀+Λ)
      hκ he hp ht (sq_nonneg _) (sq_nonneg _) hρ (by positivity) (add_nonneg hj hΛ) (split L hL)
  refine ⟨min η (min η₁ 1),min (min (min ε δ₀) (min δ₁ δ₂)) δ₃,Z,ρ,L,C,I+M+H+G+Y,
    lt_min hη (lt_min hη₁ zero_lt_one),lt_min (lt_min (lt_min hε hδ₀) (lt_min hδ₁ hδ₂)) hδ₃,hZ,hρ,hL,hC,by positivity,?_⟩
  intro n N k x₀ sh hk sk time init
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have he₁ := sh.trans (min_le_right _ _)
  have one := he₁.trans (min_le_right _ _)
  obtain ⟨m,hm,pos,fourth,kt⟩ := choose_frequency (sq_pos_of_pos hh) hk m₀
  have third : (m:ℝ)⁻¹ ≤ spacing n ^ 3 := fourth.trans (by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hh.le one (by decide))
  have space : (m:ℝ)⁻¹ ≤ spacing n ^ 2 :=
    third.trans (pow_le_pow_of_le_one hh.le one (by decide))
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
  have tested (i : ℕ) (hi : i < N) := stages N k hk (le_min_iff.mp sk₁).1 time m hm kt _
    ⟨u,u0,steps,valid,close,i,hi,rfl⟩ n one space third (okMid i hi)
  have compare (i : ℕ) (hi : i < N) := sampled_step (steps i hi) (tested i hi).1
  have hu (i : ℕ) (hi : i < N) : avg (u i) (u (i+1)) ∈ D m := by
    have near := (avg_near_path hi close).trans (small₃ k hk (le_min_iff.mp sk).2)
    simpa only [add_sub_cancel] using (ref pos hk time kt).strong i hi _ near
  have midEq (i : ℕ) : mid (S (u (i+1))) (S (u i)) = S (avg (u i) (u (i+1))) := by
    rw [avg,map_smul,map_add,mid,add_comm (S (u (i+1)))]
  have all (policy : ℕ → Phase (Grid n) → Phase (Grid n))
      (legal : Selector.Legal (moves n) (spacing n) U κ e μ k policy) :
      ∃ x : ℕ → Phase (Grid n), x 0 = x₀ ∧
      (∀ i < N, x (i+1) = policy i (x i)) ∧
      (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
      (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
      (∀ i ≤ N, observedRms (moves n) (spacing n) (x i - S (u i)) ≤ Z * (spacing n)^2) ∧
      ControlOnCells (moves n) (spacing n) k e (Z*((spacing n)^2+k^2)) N x (samplePhase f n) := by
    obtain ⟨x,x0,sel,run,inside,cells'⟩ := spaceSolve (moves n) (spacing n) k N x₀ (fun i => S (u i))
      (samplePhase f n) hh (le_min_iff.mp sh).1 hk.le (le_min_iff.mp sk₂).2 (moves_commute n)
      (fp n) time (grid_volume n).le buf start
      compare
      (fun i hi => (nodes i hi).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hΛ) (sq_nonneg k))) cells policy legal
    exact ⟨x,x0,sel,run,fun i hi => (inside i hi).1,fun i hi => (inside i hi).2,cells'⟩
  refine ⟨fun i => S (u i),buf,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi j
    obtain ⟨d,_,eqd,_,_,cap,_⟩ := compare i hi
    rw [eqd,map_smul,norm_smul,Real.norm_of_nonneg hk.le]
    exact mul_le_mul_of_nonneg_left (cap j) hk.le
  · intro i hi j x
    rw [midEq]
    exact edge m n _ (hu i hi) j x
  · intro i hi j x
    exact (first m n k N u hk (le_min_iff.mp sk₁).2 time close i hi j x).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hM,hH,hG,hY]) hh.le)
  · intro i hi j x
    exact (slope m n k (u i) (y i) _ (close i hi) (sam.projected i hi) third j x).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hI,hM,hH,hG]) (by positivity))
  · intro x
    simp only [u0]
    have d₀ := sam.projected 0 (Nat.zero_le _) x
    rw [Nat.cast_zero,zero_mul] at d₀
    exact d₀.trans (mul_le_mul (by linarith only [hI,hM,hG,hY]) third (by positivity) (by positivity))
  · intro i hi j l x
    rw [midEq]
    exact (mixed m n _ (hu i hi) j l x).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hI,hH,hG,hY]) (sq_nonneg _))
  · intro i hi
    let w := avg (u i) (u (i+1))
    obtain ⟨_,_,_,cap,_⟩ := (tested i hi).1
    obtain ⟨z,can,diff⟩ := (tested i hi).2
    refine ⟨S (Family.flow b κ e μ (s+2) w),z,?_,?_,cap,?_⟩
    · rw [← map_sub,steps i hi,map_smul]
    · rw [midEq]
      exact can
    · intro l x
      exact (diff l x).trans (mul_le_mul_of_nonneg_right (by linarith only [hI,hM,hH,hY]) (by positivity))
  · obtain ⟨x,ini,_,run,ins,_,ctrl⟩ := all _ (Selector.minimum_legal _ _ _ _ _ _ _ hh.ne' he)
    exact ⟨x,ini,run,ins,ctrl⟩
  intro x ini m hm upd ins i hi
  let q := fun i (_ : Phase (Grid n)) => x (i+1)
  obtain ⟨y,y0,step,_,_,close,_⟩ := all _ (Selector.prefer_legal _ _ _ _ _ _ _ q hh.ne' he)
  have eq : x i = y i := by
    induction i with
    | zero => exact ini.trans y0.symm
    | succ i ih =>
      rw [step i (hi.trans hm),← ih (Nat.le_of_succ_le hi)]
      exact (Selector.prefer_eq _ _ _ _ _ _ _ q i (x i) (ins _ hi) (upd i hi)).symm
  rw [eq]
  exact close i (hi.trans hm)

#print axioms reg_ref_actual
end EMKG.Full.PositiveStep
