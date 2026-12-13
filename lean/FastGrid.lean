import FastChord
import GridQuadrature

/-! A second form of the positive estimate. No cap on the full numerical
stage velocity is used. Sitewise split bounds are explicit hypotheses.
This is a local estimate on admissible endpoints, without a tube bootstrap. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem split_grid_quadrature (U : Region) (κ e μ K W L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {I : Type} [Fintype I] (R : Shifts I) (h k : ℝ)
      (x y u v a d : Phase I) (p : ℝ),
      0 ≤ k → Inside R h U x → Inside R h U y → Inside R h U u → Inside R h U v →
      y-x = k • a → v-u = k • d →
      (∀ i, Split (localEnergy κ e μ K W) h k L B (jetPair R h x u i) (jetPair R h y v i)) →
      HasDerivAt (fun s => val R h κ e μ K W (line (mid y x) a s) (line (mid v u) d s)) p 0 →
      |val R h κ e μ K W y v - val R h κ e μ K W x u - k*p| ≤
        k*Q*(defectSq R h (x-u) + defectSq R h (y-v)) := by
  obtain ⟨C,hC,est⟩ := local_chord U κ e μ K W
  refine ⟨(2*C+32*B)*L,by positivity,?_⟩
  intro I _ R h k x y u v a d p hk hx hy hu hv dy dv split hp
  have power := sum_power R h κ e μ K W U (mid y x) (mid v u) a d
    (inside_mid R h U x y hx hy) (inside_mid R h U u v hu hv)
  rw [hp.unique power, val_sum, val_sum]
  unfold defectSq mass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have smooth (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ContDiffAt ℝ 3 (localEnergy κ e μ K W) (chord (jetPair R h x u i) (jetPair R h y v i) t) := by
    have mem := chord_mem (a := jetPair R h x u i) (b := jetPair R h y v i)
      U.hv ⟨hx i,hu i⟩ ⟨hy i,hv i⟩ ht
    exact localEnergy_smooth _ _ _ _ _ _ (U.hs _ mem.1) (U.hs _ mem.2)
  have c := split_chord hk hL hB hC smooth
    (est (jetPair R h x u i) ⟨hx i,hu i⟩ (jetPair R h y v i) ⟨hy i,hv i⟩) (split i)
  have j : chord (jetPair R h x u i) (jetPair R h y v i) (1/2) =
      jetPair R h (mid y x) (mid v u) i := (jetPair_mid R h x y u v i).symm
  rw [j, jetPair_step R h x y u v a d k i dy dv, map_smul, smul_eq_mul,
    gap, gap, jetPair_norm, jetPair_norm] at c
  exact c

theorem positive_split (U : Region) (κ e μ L : ℝ) (hκ : κ ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η c B K W : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ K ∧ 0 ≤ W ∧
    (∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (x u : Phase G),
      |h| ≤ η → Inside T h U x → Inside T h U u →
      c * defectSq T h (x-u) ≤ val T h κ e μ K W x u ∧
      val T h κ e μ K W x u ≤ B * defectSq T h (x-u)) ∧
    ∀ A C : ℝ, 0 ≤ A → 0 ≤ C → ∃ D' : ℝ, 0 ≤ D' ∧
    ∀ {G : Type} [Fintype G] (T : Shifts G) (h k M : ℝ) (x y u v a b d : Phase G),
      h ≠ 0 → e ≠ 0 → 0 ≤ k → Commuting T →
      Inside T h U x → Inside T h U y → Inside T h U u → Inside T h U v →
      y-x = k • a → v-u = k • d →
      Canonical (H T h κ e μ) omega (mid y x) a →
      Canonical (H T h κ e μ) omega (mid v u) b →
      ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => mid v u) 0) L →
      (∀ i, ‖J T h i d‖ ≤ L) → defectSq T h (d-b) ≤ M →
      (∀ i, Split (localEnergy κ e μ K W) h k A C (jetPair T h x u i) (jetPair T h y v i)) →
      val T h κ e μ K W y v - val T h κ e μ K W x u ≤
        k*D'*(defectSq T h (x-u)+defectSq T h (y-v)+M) := by
  obtain ⟨η,c,B,K,W,D,hη,hc,hB,hK,hW,hD,eqv,rate⟩ :=
    stage_power U κ e μ L hκ hp ht
  refine ⟨η,c,B,K,W,hη,hc,hB,hK,hW,eqv,?_⟩
  intro A C hA hC
  obtain ⟨Q,hQ,quad⟩ := split_grid_quadrature U κ e μ K W A C hA hC
  refine ⟨D+Q,add_nonneg hD hQ,?_⟩
  intro G _ T h k M x y u v a b d hh he hk comm hx hy hu hv dy dv ha hb ref fd res sp
  obtain ⟨p,hpwr,db⟩ := rate T h (mid y x) (mid v u) a b d M hh he comm
    (inside_mid T h U x y hx hy) (inside_mid T h U u v hu hv) ha hb ref fd res
  have g := (abs_le.mp (quad T h k x y u v a d p hk hx hy hu hv dy dv sp hpwr)).2
  have z := defect_mid T h x y u v
  have nn := (obs_nonneg T h _).trans res
  linarith only [g, mul_le_mul_of_nonneg_left db hk,
    mul_le_mul_of_nonneg_left z (mul_nonneg hk hD), mul_nonneg (mul_nonneg hk hQ) nn]

#print axioms split_grid_quadrature
#print axioms positive_split
end EMKG.Full.PositiveStep
