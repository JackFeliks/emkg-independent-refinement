import MainLimit

/-! A direct input for the energy estimate from the variable-coefficient proof.

Adapted from Join, PhysicalBranch, Filtered and MainLimit of the time-reference
packet. The intermediate problem now starts from a Tube and calls time_nodes
directly. The constants for stage power and time consistency are those in
Tube, with no second conversion through Spectral. The caller supplies the
actual continuum equations when it derives the time defect. Here the defect
is already part of Tube. The archived sampler, profile and threshold lemmas,
the lattice comparison, Approximation, Rate and Rate.converges are reused.
-/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

/-- Two constructed trajectories, with independent thresholds. -/
theorem tube_joined (U : Region) (κ e μ L P t ρ V H Λ B c C a A r : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X) (hr : 0 < ρ) (hV : 0 < V)
    (hH : 0 ≤ H) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 ≤ a) (hA : 0 ≤ A) (hs : 0 < r)
    (law : SplitLaw U κ e μ L) :
    ∃ η δ R Z : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ R ∧ 0 ≤ Z ∧
    ∀ {I : Type} [Fintype I] [Nonempty I] (T : Shifts I) (h k m : ℝ) (N : ℕ)
      (x₀ : Phase I) (f : ℝ → Phase I)
      {D Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : D → D) (M : D → Form D)
      (weak : D →ₗ[ℝ] Y) (y : ℕ → D) (S : D →ₗ[ℝ] Phase I),
      0 < h → h ≤ η → 0 < k → k ≤ δ → Commuting T → BallFP T h →
      (N:ℝ)*k ≤ t → (Fintype.card I:ℝ)*h^3 ≤ V →
      HasBallFP D → TimeRef.Tube F M weak y N k c C a A r →
      Sampling U T h k H ρ Λ m N S y f →
      observedRms T h (x₀-f 0) ≤ B*h^2 →
      (∀ i < N, ∀ w, ‖w-avg (y i) (y (i+1))‖ ≤ r → SpatialTest T h κ e μ L P S F w) →
      ∃ (u : ℕ → D) (x : ℕ → Phase I),
        u 0 = y 0 ∧ (∀ i < N, u (i+1)-u i = k • F (avg (u i) (u (i+1)))) ∧
        (∀ i ≤ N, ‖u i-y i‖ ≤ R*k^2) ∧
        x 0 = x₀ ∧ (∀ i < N, Update T h κ e μ k (x i) (x (i+1))) ∧
        (∀ i ≤ N, Inside T h U (x i) ∧ observedRms T h (x i-S (u i)) ≤ Z*h^2) ∧
        ControlOnCells T h k e (Z*(h^2+k^2)) N x f := by
  obtain ⟨δ₀,R,hδ₀,hR,timeSolve⟩ := time_nodes c C a A t r hc hC ha hA hs
  let J₀ := H*R+H
  have hj : 0 ≤ J₀ := by unfold J₀; positivity
  obtain ⟨δ₁,hδ₁,small⟩ := close_window hj hr
  obtain ⟨η,δ₂,Z,hη,hδ₂,hZ,spaceSolve⟩ :=
    independent_branch U κ e μ L ((B+H)^2) (P^2) t ρ V (J₀+Λ)
      hκ he hp ht (sq_nonneg _) (sq_nonneg _) hr hV (add_nonneg hj hΛ) law
  refine ⟨η,min δ₀ (min δ₁ δ₂),R,Z,hη,lt_min hδ₀ (lt_min hδ₁ hδ₂),hR,hZ,?_⟩
  intro I _ _ T h k m N x₀ f D Y _ _ _ _ F M weak y S hh sh hk sk comm fp
    time volume tfp tube sam init test
  obtain ⟨u,u0,steps,close,cap⟩ := timeSolve F M weak y N k hk
    (sk.trans (min_le_left _ _)) time tfp tube
  have limits := sk.trans (min_le_right _ _)
  have size := small k hk (limits.trans (min_le_left _ _))
  have point := sample_error sam hH close
  have buf (i : ℕ) (hi : i ≤ N) : BufferAt U T h (S (u i)) ρ :=
    move_buffer (sam.clearance i hi) (fun j => (point i hi j).trans size)
  have nodes (i : ℕ) (hi : i ≤ N) : observedRms T h (S (u i) - f (i*k)) ≤ J₀*k^2 :=
    point_to_rms (by positivity) (point i hi)
  have cells := cell_error (u:=fun i => S (u i)) hk.le hΛ sam.regular nodes
  have start : defectSq T h (x₀-S (u 0)) ≤ (B+H)^2*(Fintype.card I:ℝ)*(h^2)^2 := by
    rw [u0]
    refine start_budget hB hH init ?_
    intro i
    have d := sam.projected 0 (Nat.zero_le _) i
    rw [Nat.cast_zero,zero_mul] at d
    exact d.trans (mul_le_mul_of_nonneg_left sam.space hH)
  have cmp := auxiliary_compare steps (fun i hi => (close i hi).trans cap) test
  obtain ⟨x,run⟩ := spaceSolve T h k N x₀ (fun i => S (u i)) f hh sh hk.le
    (limits.trans (min_le_right _ _)) comm fp time volume buf start cmp
    (fun i hi => (nodes i hi).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hΛ) (sq_nonneg k))) cells
  exact ⟨u,x,u0,steps,close,run⟩

variable {D : Type}

/-- Local tests at a chosen grid and cutoff. -/
def TubeReady (κ e μ t H Q c C a A r : ℝ) (f : Fields) (K : Set D)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint) (n N m : ℕ) (k : ℝ) : Prop :=
  ∃ (E W : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
    (F : E → E) (M : E → Form E) (weak : E →ₗ[ℝ] W)
    (y : ℕ → E) (S : E →ₗ[ℝ] Phase (Grid n)),
    HasBallFP E ∧ TimeRef.Tube F M weak y N k c C a A r ∧
    (∀ i p, ‖J (moves n) (spacing n) i (S p)‖ ≤ H*‖p‖) ∧
    (∀ j ≤ N, ∀ i, ‖J (moves n) (spacing n) i (S (y j)-samplePhase f n (j*k))‖ ≤ H*(m:ℝ)⁻¹) ∧
    (∀ j < N, ∀ w, ‖w-avg (y j) (y (j+1))‖ ≤ r →
      ∃ d ∈ K, ∃ (g : Fields) (s : ℝ), RegularFields g ∧ PeriodicFields g ∧
        EncodesSlice κ e μ t Z V R d g ∧ s ∈ Icc 0 t ∧ S w = samplePhase g n s ∧
        ∀ i, ‖J (moves n) (spacing n) i (S (F w) -
          samplePhase (asFields (euler (continuumFlux κ e μ g))) n s)‖ ≤ Q*(m:ℝ)⁻¹)

/-- Grid-independent input for one time mesh and one auxiliary cutoff. -/
def TubeData (κ e μ t b c C a A r : ℝ) (f : Fields) (K : Set D)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint) (N m : ℕ) (k : ℝ) : Prop :=
  ∃ (E W X Y : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
    (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (F : E → E) (M : E → Form E) (weak : E →ₗ[ℝ] W)
    (y : ℕ → E) (O : Window X m) (I : Window Y m)
    (ℓ : E →ₗ[ℝ] X) (p : E →ₗ[ℝ] Y) (G : Y → X)
    (L : X →ₗ[ℝ] Spatial → CanonicalPoint),
    HasBallFP E ∧ TimeRef.Tube F M weak y N k c C a A r ∧
    (∀ v, ‖ℓ v‖ ≤ ‖v‖) ∧
    (∀ n, spacing n ≤ 1 → ∀ i v, ‖J (moves n) (spacing n) i (sliceSampler n (L v))‖ ≤ b*‖v‖) ∧
    (∀ j ≤ N, ∃ v, L v = canonicalSlice f (j*k) ∧ ℓ (y j) = O.op v ∧ O.Moment b v) ∧
    (∀ j < N, ∀ w, ‖w-avg (y j) (y (j+1))‖ ≤ r →
      ∃ d ∈ K, ∃ (g : Fields) (s : ℝ), RegularFields g ∧ PeriodicFields g ∧
        EncodesSlice κ e μ t Z V R d g ∧ s ∈ Icc 0 t ∧ L (ℓ w) = canonicalSlice g s ∧
        L (G (p w)) = canonicalSlice (asFields (euler (continuumFlux κ e μ g))) s ∧
        ℓ (F w) = O.op (G (I.op (p w))) ∧ I.Moment b (p w) ∧ O.Moment b (G (I.op (p w))) ∧
        ‖G (I.op (p w)) - G (p w)‖ ≤ b*‖I.op (p w) - p w‖)

theorem ready_of_tube {κ e μ t b c C a A r : ℝ} {f : Fields} {K : Set D}
    {Z : D × ProfilePoint → Jet} {V : D × ProfilePoint → CanonicalPoint}
    {R : ℝ × (D × ProfilePoint) → CanonicalPoint} {n N m : ℕ} {k : ℝ}
    (hf : RegularFields f) (one : spacing n ≤ 1) (hm : 0 < (m:ℝ)) (hb : 1 ≤ b)
    (data : TubeData κ e μ t b c C a A r f K Z V R N m k) :
    TubeReady κ e μ t (b*b) (b*(b+b*b)) c C a A r f K Z V R n N m k := by
  obtain ⟨E,W,X,Y,_,_,_,_,_,_,_,_,F,M,weak,y,O,I,ℓ,p,G,L,fp,tube,low,obs,nodes,stages⟩ := data
  let S := (sliceSampler n).comp (L.comp ℓ)
  have pb : 0 ≤ b := zero_le_one.trans hb
  have hh : b ≤ b*b := le_mul_of_one_le_right pb hb
  refine ⟨E,W,_,_,_,_,F,M,weak,y,S,fp,tube,?_,?_,?_⟩
  · intro i v
    exact (obs n one i (ℓ v)).trans (mul_le_mul hh (low v) (norm_nonneg _) (by positivity))
  · intro j hj i
    obtain ⟨v,hv,eq,mv⟩ := nodes j hj
    change ‖J _ _ _ (sliceSampler n (L (ℓ (y j))) - _)‖ ≤ _
    rw [← sliceSampler_eq n f (j*k) hf,← hv,← map_sub,← map_sub,eq,mul_assoc]
    exact (obs n one i _).trans (mul_le_mul_of_nonneg_left (O.error hm pb mv) pb)
  · intro j hj w hw
    obtain ⟨d,hd,g,s,hg,pg,rep,hs,state,vel,field,mv,mg,lip⟩ := stages j hj w hw
    refine ⟨d,hd,g,s,hg,pg,rep,hs,?_,?_⟩
    · change sliceSampler n (L (ℓ w)) = _
      rw [state,sliceSampler_eq n g s hg]
    · intro i
      have cont : ∀ i, Continuous ((asFields (euler (continuumFlux κ e μ g))).A i) := by
        intro u
        exact (continuous_apply u).comp (euler_smooth_periodic κ e μ g hg pg).1.continuous.snd.fst.fst
      change ‖J _ _ _ (sliceSampler n (L (ℓ (F w))) - _)‖ ≤ _
      rw [← sliceSampler_eq_of_continuous n _ s cont,← vel,← map_sub,← map_sub,field,
        mul_assoc b (b+b*b)]
      exact (obs n one i _).trans
        (mul_le_mul_of_nonneg_left (filtered_field O I hm pb G (p w) mv mg lip) pb)

variable [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem tube_branch (U : Region) (κ e μ t H Q B c C a A r : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hH : 0 ≤ H) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 ≤ a) (hA : 0 ≤ A) (hs : 0 < r)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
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
      TubeReady κ e μ t H Q c C a A r f K Z V R n N m k) :
    ∃ η δ b : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ b ∧
    ∀ (n N : ℕ) (k : ℝ) (x₀ : Phase (Grid n)), spacing n ≤ η → 0 < k → k ≤ δ →
      (N:ℝ)*k ≤ t → observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
      Approximation U κ e μ f n N k (b*((spacing n)^2+k^2)) x₀ := by
  obtain ⟨L,P,hL,_,grid⟩ := compact_slice κ e μ t Q he hQ K kc kv Z V R hz hd hv hr
  obtain ⟨η₁,ρ,hη₁,hρ,buf⟩ := uniform_clearance U f hf pf t ui
  obtain ⟨Λ,hΛ,reg⟩ := regular_cells f hf pf t
  obtain ⟨η,δ,R₀,b,hη,hδ,_,hb,get⟩ :=
    tube_joined U κ e μ L P t ρ ((2*π)^3) H Λ B c C a A r
      hκ he hp ht hρ (by positivity) hH hΛ hB hc hC ha hA hs (split L hL)
  refine ⟨min η (min η₁ (min η₀ 1)),min δ δ₀,b,
    lt_min hη (lt_min hη₁ (lt_min pe zero_lt_one)),lt_min hδ pd,hb,?_⟩
  intro n N k x₀ sh hk sk time start
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have he₁ := sh.trans (min_le_right _ _)
  have he₀ := he₁.trans (min_le_right _ _)
  have one := he₀.trans (min_le_right _ _)
  obtain ⟨m,hm,pos,space,kt⟩ := choose_frequency hh hk m₀
  obtain ⟨E,W,_,_,_,_,F,M,weak,y,S,tfp,tube,bounded,proj,slices⟩ :=
    supply n N k (he₀.trans (min_le_left _ _)) hk (sk.trans (min_le_right _ _)) time m hm space kt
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
      (fp n) time (grid_volume n).le tfp tube sam start test
  exact ⟨x,x0,step,fun i hi => (nodes i hi).1,cells⟩

/-- The same independent limit follows from the direct energy input.
In particular, no representation of a scalar by arbitrary Fourier data
is used in this implication. -/
theorem tube_limit (U : Region) (κ e μ t b B c C a A r : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hb : 1 ≤ b) (hB : 0 ≤ B)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 ≤ a) (hA : 0 ≤ A) (hs : 0 < r)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (K : Set D) (kc : IsCompact K) (kv : Convex ℝ K)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (hz : ∀ p ∈ K ×ˢ slabBox t 1, ContDiffAt ℝ 1 Z p)
    (hd : ∀ p ∈ K ×ˢ slabBox t 1, Domain (Z p))
    (hv : ContDiffOn ℝ 1 V (K ×ˢ slabBox t 1))
    (hr : ∀ z ∈ Icc (-1:ℝ) 1 ×ˢ (K ×ˢ slabBox t 1), ContDiffAt ℝ 3 R z)
    (m₀ : ℕ) (δ₀ : ℝ) (pd : 0 < δ₀)
    (supply : ∀ (N : ℕ) (k : ℝ), 0 < k → k ≤ δ₀ → (N:ℝ)*k ≤ t →
      ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ k^2 → TubeData κ e μ t b c C a A r f K Z V R N m k) :
    Rate U κ e μ t B f := by
  have pb : 0 ≤ b := zero_le_one.trans hb
  refine tube_branch U κ e μ t (b*b) (b*(b+b*b)) B c C a A r
    hκ he hp ht (by positivity) (by positivity) hB hc hC ha hA hs split fp
    f hf pf ui K kc kv Z V R hz hd hv hr m₀ 1 δ₀ zero_lt_one pd ?_
  intro n N k sh hk sk time m hm _ kt
  have pm : 0 < m := (Nat.zero_le m₀).trans_lt hm
  exact ready_of_tube hf sh (by exact_mod_cast pm) hb (supply N k hk sk time m hm kt)

#print axioms tube_joined
#print axioms TubeReady
#print axioms TubeData
#print axioms ready_of_tube
#print axioms tube_branch
#print axioms tube_limit
end EMKG.Full.PositiveStep
