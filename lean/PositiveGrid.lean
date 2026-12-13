import GridQuadrature
import Trajectory

/-! Positive control on a full EMKG grid by the canonical midpoint equations.
In particular no one-step inequality, symbol identification or error estimate
for an independently evolved matter subsystem is part of the input. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem positive_grid (U : Region) (κ e μ L : ℝ) (hκ : κ ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η c B K W D : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ K ∧ 0 ≤ W ∧ 0 ≤ D ∧
      OneStep U κ e μ L η c B K W D := by
  obtain ⟨η,c,B,K,W,D,hη,hc,hB,hK,hW,hD,eqv,rate⟩ :=
    stage_power U κ e μ L hκ hp ht
  obtain ⟨Q,hQ,quad⟩ := grid_quadrature U κ e μ K W L
  refine ⟨η,c,B,K,W,D+Q,hη,hc,hB,hK,hW,add_nonneg hD hQ,eqv,?_⟩
  intro G _ T h k M x y u v _ hh he hk comm hx hy hu hv data
  obtain ⟨a,b,d,dy,dv,ha,hb,ref,fd,fa,res⟩ := data
  obtain ⟨p,hpwr,db⟩ := rate T h (mid y x) (mid v u) a b d M hh he comm
    (inside_mid T h U x y hx hy) (inside_mid T h U u v hu hv) ha hb ref fd res
  have g := (abs_le.mp (quad T h k x y u v a d p hk hx hy hu hv dy dv fa fd hpwr)).2
  have z := defect_mid T h x y u v
  have nn := (obs_nonneg T h _).trans res
  linarith only [g, mul_le_mul_of_nonneg_left db hk,
    mul_le_mul_of_nonneg_left z (mul_nonneg hk hD), mul_nonneg (mul_nonneg hk hQ) nn]

/-- A rectangle of mesh widths and time steps. The path assumptions are
separate. They do not assert that any such branch exists. -/
theorem positive_nodes (U : Region) (κ e μ L A P t : ℝ) (hκ : κ ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (hA : 0 ≤ A) (hP : 0 ≤ P) :
    ∃ η δ Z : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ Z ∧
    ∀ {G : Type} [Fintype G] [Nonempty G] (T : Shifts G) (h k : ℝ) (N : ℕ)
      (x u : ℕ → Phase G),
      |h| ≤ η → h ≠ 0 → e ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T → (N:ℝ)*k ≤ t →
      (∀ i ≤ N, Inside T h U (x i)) → (∀ i ≤ N, Inside T h U (u i)) →
      defectSq T h (x 0-u 0) ≤ A*(Fintype.card G:ℝ)*(h^2+k^2)^2 →
      (∀ i < N, StepData T h κ e μ L (x i) (x (i+1)) (u i) (u (i+1)) k
        (P*(Fintype.card G:ℝ)*(h^2+k^2)^2)) →
      ∀ i ≤ N, Real.sqrt (defectSq T h (x i-u i)/(Fintype.card G:ℝ)) ≤
        Z * (h^2+k^2) := by
  obtain ⟨η,c,B,K,W,D,hη,hc,hB,_,_,hD,one⟩ := positive_grid U κ e μ L hκ hp ht
  let R := D/c + D*P
  have nn : 0 ≤ R := by unfold R; positivity
  refine ⟨η,(1/2)/(1+R),rmsFactor c B D A P t,hη,by positivity,Real.sqrt_nonneg _,?_⟩
  intro G _ _ T h k N x u sh hh he hk sk comm time hx hu initial steps
  have small : k*R ≤ 1/2 := by
    have d := (le_div_iff₀ (show 0 < 1+R by positivity)).mp sk
    linarith only [hk,d]
  exact tracking one hc hB hD hA hP T h k N x u sh hh he hk comm small time hx hu initial steps

#print axioms positive_grid
#print axioms positive_nodes
end EMKG.Full.PositiveStep
