import Independent
import ActualPolicy

/-! Strengthens the existing comparison proof with an arbitrary admissible
root choice at every step. Constants precede the choice of policy. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem choose_track (U : Region) (κ e μ L A P t ρ : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hr : 0 < ρ) (law : SplitLaw U κ e μ L) :
    ∃ η δ σ R : ℝ, 0 < η ∧ 0 < δ ∧ 0 < σ ∧ 0 ≤ R ∧
    ∀ {I : Type} [Fintype I] [Nonempty I] (T : Shifts I) (h k τ : ℝ) (N : ℕ)
      (x₀ : Phase I) (u : ℕ → Phase I),
      |h| ≤ η → h ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T → BallFP T h →
      (N:ℝ)*k ≤ t → 0 ≤ τ → (Fintype.card I:ℝ)*τ^2 ≤ σ →
      (∀ i ≤ N, BufferAt U T h (u i) ρ) →
      defectSq T h (x₀-u 0) ≤ A*(Fintype.card I:ℝ)*τ^2 →
      (∀ i < N, Compare T h κ e μ L k (P*(Fintype.card I:ℝ)*τ^2) (u i) (u (i+1))) →
      ∀ p : ℕ → Phase I → Phase I, Selector.Legal T h U κ e μ k p →
      ∃ x : ℕ → Phase I, x 0 = x₀ ∧
        (∀ i < N, x (i+1) = p i (x i)) ∧
        (∀ i < N, Update T h κ e μ k (x i) (x (i+1))) ∧
        ∀ i ≤ N, Inside T h U (x i) ∧ observedRms T h (x i-u i) ≤ R*τ ∧
          charge T h e (x i) = charge T h e x₀ := by
  obtain ⟨η,δ,Z,hη,hδ,hZ,make⟩ := next_node U κ e μ L hκ he hp ht law
  obtain ⟨γ,c,B,K,W,D,hγ,hc,hB,hD,eqv,cost⟩ := uncapped U κ e μ L hκ he hp ht law
  let R := rmsFactor c B D A P t
  obtain ⟨σ,hσ,choices⟩ := margins (R:=R) hA hP hr hZ
  let C := D/c + D*P
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨min η γ,min δ ((1/2)/(1+C)),σ,R,lt_min hη hγ,lt_min hδ (by positivity),
    hσ,Real.sqrt_nonneg _,?_⟩
  intro I _ _ T h k τ N x₀ u sh hh hk sk comm fp time hτ tiny buf init cmp p legal
  let m := (Fintype.card I:ℝ)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨r,rr,ra,rb,rz⟩ := choices m τ hm.le tiny
  have ki : k*C ≤ 1/2 := by
    have d := (le_div_iff₀ (show 0 < 1+C by positivity)).mp (sk.trans (min_le_right _ _))
    linarith only [d,hk]
  have ug (i : ℕ) (hi : i ≤ N) := plain_inside (buf i hi) hr
  have gx := buffered (buf 0 (Nat.zero_le _)) hr (init.trans (ra.trans rb))
  have start := eqv T h x₀ (u 0) (sh.trans (min_le_right _ _)) gx (ug 0 (Nat.zero_le _))
  let E := fun i x => val T h κ e μ K W x (u i)
  let F := fun i x => defectSq T h (x-u i)
  let S := fun (i : ℕ) x y => Inside T h U y ∧ Update T h κ e μ k x y ∧ y = p i x
  have step (i : ℕ) (hi : i < N) (x : Phase I) (bx : F i x ≤ r) :
      ∃ y, S i x y ∧ c * F (i+1) y ≤ E (i+1) y ∧
      E (i+1) y - E i x ≤ k*D*(F i x + F (i+1) y + P*m*τ^2) := by
    have close := bx.trans rb
    have margin := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add_left bx (P*m*τ^2)) hZ.le) rz
    have available := make T h k _ ρ x (u i) (u (i+1)) (sh.trans (min_le_left _ _)) hh
      hk (sk.trans (min_le_left _ _)) comm fp hr (buf i hi.le) (buf _ hi) (cmp i hi) close margin
    have ax := buffered (buf i hi.le) hr close
    let y := p i x
    obtain ⟨gy,upd⟩ := legal i x ax available
    exact ⟨y,⟨gy,upd,rfl⟩,(eqv T h y _ (sh.trans (min_le_right _ _)) gy (ug _ hi)).1,
      cost T h k _ x y (u i) (u (i+1)) (sh.trans (min_le_right _ _)) hh hk comm
        ax gy (ug i hi.le) (ug _ hi) upd (cmp i hi)⟩
  obtain ⟨x,x0,steps,bounds⟩ := prefix_exists E F S x₀ N hc hB hD hk hA hP hm hτ ki time rr
    (fun i z => obs_nonneg T h (z-u i)) start.1 start.2 init step
  refine ⟨x,x0,fun i hi => (steps i hi).2.2,fun i hi => (steps i hi).2.1,?_⟩
  intro i hi
  refine ⟨?_,bounds i hi,?_⟩
  · cases i with
    | zero => rw [x0]; exact gx
    | succ i => exact (steps i hi).1
  · induction i with
    | zero => rw [x0]
    | succ i ih => exact (charge_update comm hh (steps i hi).2.1).trans (ih (Nat.le_of_succ_le hi))

theorem choose_independent (U : Region) (κ e μ L A P t ρ V H : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hr : 0 < ρ) (hV : 0 < V) (hH : 0 ≤ H)
    (law : SplitLaw U κ e μ L) :
    ∃ η δ Z : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ Z ∧
    ∀ {I : Type} [Fintype I] [Nonempty I] (T : Shifts I) (h k : ℝ) (N : ℕ)
      (x₀ : Phase I) (u : ℕ → Phase I) (f : ℝ → Phase I),
      0 < h → h ≤ η → 0 ≤ k → k ≤ δ → Commuting T → BallFP T h →
      (N:ℝ)*k ≤ t → (Fintype.card I:ℝ)*h^3 ≤ V →
      (∀ i ≤ N, BufferAt U T h (u i) ρ) →
      defectSq T h (x₀-u 0) ≤ A*(Fintype.card I:ℝ)*(h^2)^2 →
      (∀ i < N, Compare T h κ e μ L k (P*(Fintype.card I:ℝ)*(h^2)^2) (u i) (u (i+1))) →
      (∀ i ≤ N, observedRms T h (u i - f (i*k)) ≤ H*k^2) →
      (∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1,
        observedRms T h (affine θ (u i) (u (i+1)) - f (i*k+θ*k)) ≤ H*k^2) →
      ∀ p : ℕ → Phase I → Phase I, Selector.Legal T h U κ e μ k p →
      ∃ x : ℕ → Phase I, x 0 = x₀ ∧
        (∀ i < N, x (i+1) = p i (x i)) ∧
        (∀ i < N, Update T h κ e μ k (x i) (x (i+1))) ∧
        (∀ i ≤ N, Inside T h U (x i) ∧ observedRms T h (x i-u i) ≤ Z*h^2) ∧
        ControlOnCells T h k e (Z*(h^2+k^2)) N x f := by
  obtain ⟨η,δ,σ,R,hη,hδ,hσ,hR,make⟩ :=
    choose_track U κ e μ L A P t ρ hκ he hp ht hA hP hr law
  refine ⟨min η (σ/V),δ,R+H,lt_min hη (by positivity),hδ,add_nonneg hR hH,?_⟩
  intro I _ _ T h k N x₀ u f hh sh hk sk comm fp time volume buf init cmp nodes cells p legal
  have tiny := spatial_budget hh hV volume (sh.trans (min_le_right _ _))
  obtain ⟨x,x0,sel,steps,bounds⟩ := make T h k (h^2) N x₀ u
    ((abs_of_pos hh).le.trans (sh.trans (min_le_left _ _))) hh.ne' hk sk comm fp time
    (sq_nonneg h) tiny buf init cmp p legal
  have sum : R*h^2+H*k^2 ≤ (R+H)*(h^2+k^2) := by
    linarith only [mul_nonneg hR (sq_nonneg k), mul_nonneg hH (sq_nonneg h)]
  refine ⟨x,x0,sel,steps,fun i hi => ⟨(bounds i hi).1,(bounds i hi).2.1.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hH) (sq_nonneg h))⟩,?_,?_⟩
  · intro i hi
    have d := observed_add (bounds i hi).2.1 (nodes i hi)
    rw [sub_add_sub_cancel] at d
    exact ⟨d.trans sum,(bounds i hi).2.2.trans (by rw [x0])⟩
  · intro i hi θ hθ
    exact (observed_affine hθ (bounds i hi.le).2.1 (bounds (i+1) hi).2.1 (cells i hi θ hθ)).trans sum

#print axioms choose_independent

end EMKG.Full.PositiveStep
