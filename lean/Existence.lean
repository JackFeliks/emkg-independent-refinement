import Implicit
import Prefix
import PositiveLimit

/-! Continuation on any mesh with small unnormalized squared defect.
The reference trajectory is provided. The numerical trajectory is constructed. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem buffered {G : Type} [Fintype G] {T : Shifts G} {h ρ : ℝ} {U : Region}
    {u x : Phase G} (buf : BufferAt U T h u ρ) (hr : 0 < ρ)
    (small : defectSq T h (x-u) ≤ (ρ/8)^2) : Inside T h U x := by
  have sm : defectSq T h (x-u) ≤ ρ^2 := by
    exact small.trans (by nlinarith only [sq_nonneg ρ])
  simpa only [add_sub_cancel] using inside_add buf hr sm

theorem plain_inside {G : Type} [Fintype G] {T : Shifts G} {h ρ : ℝ} {U : Region}
    {u : Phase G} (buf : BufferAt U T h u ρ) (hr : 0 < ρ) : Inside T h U u :=
  fun i => buf i _ (by rw [sub_self,norm_zero]; exact hr.le)

theorem charge_update {G : Type} [Fintype G] {T : Shifts G}
    {h κ e μ k : ℝ} {x y : Phase G} (comm : Commuting T) (hh : h ≠ 0)
    (upd : Update T h κ e μ k x y) : charge T h e y = charge T h e x := by
  obtain ⟨a,dy,hw⟩ := upd
  exact Repair.Midpoint.Gauge.canonicalConservation T h e k _ x.2 y.2 a.2
    (matter_canonical hw)
    (Repair.Midpoint.Gauge.repairedInvariant T comm h e hh _ _) (congrArg Prod.snd dy)

theorem margins {R A P ρ Z : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hr : 0 < ρ) (hZ : 0 < Z) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ m τ : ℝ, 0 ≤ m → m*τ^2 ≤ σ →
      ∃ r : ℝ, (R*τ)^2*m ≤ r ∧ A*m*τ^2 ≤ r ∧ r ≤ (ρ/8)^2 ∧
        Z*(r+P*m*τ^2) < (ρ/4)^2 := by
  let a := R^2 + A + 1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨min ((ρ/8)^2/a) (((ρ/4)^2/2)/(Z*(a+P))),by positivity,?_⟩
  intro m τ hm sm
  have b := (le_div_iff₀ ha).mp (sm.trans (min_le_left _ _))
  have g := (le_div_iff₀ (show 0 < Z*(a+P) by positivity)).mp (sm.trans (min_le_right _ _))
  refine ⟨m*τ^2*a,?_,?_,b,?_⟩
  · rw [show (R*τ)^2*m = m*τ^2*R^2 by ring]
    exact mul_le_mul_of_nonneg_left (show R^2 ≤ a by unfold a; linarith) (by positivity)
  · have l : A ≤ a := by unfold a; nlinarith only [sq_nonneg R]
    exact (show A*m*τ^2 = m*τ^2*A by ring).le.trans
      (mul_le_mul_of_nonneg_left l (by positivity))
  · linarith only [g,show 0 < ρ^2 by positivity]

theorem exists_track (U : Region) (κ e μ L A P t ρ : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0)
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
      ∃ x : ℕ → Phase I, x 0 = x₀ ∧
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
  intro I _ _ T h k τ N x₀ u sh hh hk sk comm fp time hτ tiny buf init cmp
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
  let S := fun (_ : ℕ) x y => Inside T h U y ∧ Update T h κ e μ k x y
  have step (i : ℕ) (hi : i < N) (x : Phase I) (bx : F i x ≤ r) :
      ∃ y, S i x y ∧ c * F (i+1) y ≤ E (i+1) y ∧
      E (i+1) y - E i x ≤ k*D*(F i x + F (i+1) y + P*m*τ^2) := by
    have close := bx.trans rb
    have margin := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add_left bx (P*m*τ^2)) hZ.le) rz
    obtain ⟨y,gy,upd⟩ := make T h k _ ρ x (u i) (u (i+1)) (sh.trans (min_le_left _ _)) hh
      hk (sk.trans (min_le_left _ _)) comm fp hr (buf i hi.le) (buf _ hi) (cmp i hi) close margin
    have ax := buffered (buf i hi.le) hr close
    exact ⟨y,⟨gy,upd⟩,(eqv T h y _ (sh.trans (min_le_right _ _)) gy (ug _ hi)).1,
      cost T h k _ x y (u i) (u (i+1)) (sh.trans (min_le_right _ _)) hh hk comm
        ax gy (ug i hi.le) (ug _ hi) upd (cmp i hi)⟩
  obtain ⟨x,x0,steps,bounds⟩ := prefix_exists E F S x₀ N hc hB hD hk hA hP hm hτ ki time rr
    (fun i z => obs_nonneg T h (z-u i)) start.1 start.2 init step
  refine ⟨x,x0,fun i hi => (steps i hi).2,?_⟩
  intro i hi
  refine ⟨?_,bounds i hi,?_⟩
  · cases i with
    | zero => rw [x0]; exact gx
    | succ i => exact (steps i hi).1
  · induction i with
    | zero => rw [x0]
    | succ i ih => exact (charge_update comm hh (steps i hi).2).trans (ih (Nat.le_of_succ_le hi))

#print axioms buffered
#print axioms plain_inside
#print axioms charge_update
#print axioms margins
#print axioms exists_track
end EMKG.Full.PositiveStep
