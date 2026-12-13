import CoupledFlow
import ProductWords
import Transfer

/-! The grid is (Z/(n+1))³ with the coordinate translations and spacing
2π/(n+1). The reference data, including the canonical comparison velocity,
are given without choosing any numerical solution. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave q)
open Repair.ProductWords (Torus axis step step_pos)
open scoped Real Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 110000

abbrev Grid (n : ℕ) := Torus (n+1)
def moves (n : ℕ) : Shifts (Grid n) := fun i => Equiv.addRight (axis (n+1) i)
def spacing (n : ℕ) := step (n+1)

theorem moves_commute (n : ℕ) : Commuting (moves n) := by
  intro i j x
  change x + axis (n+1) j + axis (n+1) i = x + axis (n+1) i + axis (n+1) j
  exact add_right_comm _ _ _

theorem grid_volume (n : ℕ) : (Fintype.card (Grid n) : ℝ) * spacing n ^ 3 = (2*π)^3 := by
  have hc : Fintype.card (Grid n) = (n+1)^3 := by
    change Fintype.card (Fin 3 → ZMod (n+1)) = _
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hc, spacing, step, Nat.cast_pow, div_pow]
  have hn : (0:ℝ) < ↑(n+1:ℕ) := by positivity
  field_simp

theorem spacing_limit : Tendsto spacing atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (↑(n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop hn

/-- Probe only the initial data or the residual d-b. A forward spatial
difference is needed on configurations only. -/
def Tested {G : Type} [Fintype G] (T : Shifts G) (h κ e μ : ℝ)
    (v : ℝ → Phase G) (L τ : ℝ) (probe : Phase G → Prop) : Prop :=
  ∀ s ∈ Icc 0 τ, ReferenceBounds T (2*h)⁻¹ (readout T h κ v s) L ∧
    ∃ d b : Phase G, HasDerivAt v d s ∧ Canonical (H T h κ e μ) omega (v s) b ∧
      (∀ x, ‖J T h x d‖ ≤ L) ∧ probe (d-b)

def rms (n : ℕ) (u v : ℝ → Phase (Grid n)) (t : ℝ) :=
  √(defectSq (moves n) (spacing n) (u t-v t)/Fintype.card (Grid n))

def GridConclusion (U : Region) (κ e μ τ : ℝ) (v : ∀ n : ℕ, ℝ → Phase (Grid n)) : Prop :=
  ∃ (C : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧
    (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (v n) τ C (v n 0) (u n)) ∧
    TendstoUniformlyOn (fun n => rms n (u n) (v n)) (fun _ => 0) atTop (Icc 0 τ)

theorem grid_prepared (n : ℕ) (U : Region) (κ e μ L τ P δ : ℝ)
    (v : ℝ → Phase (Grid n)) (hP : 0 ≤ P) (hb : Buffer (moves n) (spacing n) U v δ τ)
    (ht : Tested (moves n) (spacing n) κ e μ v L τ
      (fun y => FirstBound (moves n) (spacing n) y P)) :
    Prepared (moves n) (spacing n) U v κ e μ L τ 0 (4*P^2) δ ((2*π)^3) (v 0) := by
  refine ⟨moves_commute n,(grid_volume n).le,hb,?_,?_⟩
  · have hz (x : Grid n) : J (moves n) (spacing n) x 0 = 0 :=
      (J (moves n) (spacing n) x).map_zero
    simp [defectSq, mass, hz]
  · intro s hs
    obtain ⟨hr,d,b,hd,hc,hv,hfirst⟩ := ht s hs
    have H := first_bound_mean (moves n) (spacing n) _ P hP (moves_commute n) hfirst
    exact ⟨hr,d,b,hd,hc,hv,(div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Grid n))).mp H⟩

theorem torus_limit (U : Region) (κ e μ L τ P δ : ℝ) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hP : 0 ≤ P) (hδ : 0 < δ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X)
    (v : ∀ n : ℕ, ℝ → Phase (Grid n))
    (data : ∀ᶠ n in atTop, Buffer (moves n) (spacing n) U (v n) δ τ ∧
      Tested (moves n) (spacing n) κ e μ (v n) L τ
        (fun y => FirstBound (moves n) (spacing n) y P)) :
    GridConclusion U κ e μ τ v := by
  obtain ⟨η,C,hη,hC,flow⟩ := coupled_flow U κ e μ L τ 0 (4*P^2) δ ((2*π)^3)
    he hτ le_rfl (by positivity) hδ (by positivity) hp ht symbols
  let R (n : ℕ) := Solves (moves n) (spacing n) κ e μ U (v n) τ C (v n 0)
  have ex : ∀ᶠ n in atTop, ∃ u, R n u := by
    filter_upwards [data, spacing_limit.eventually (gt_mem_nhds hη)] with n hd hs
    exact flow (moves n) _ _ _ (step_pos (n+1)) hs
      (grid_prepared n U κ e μ L τ P δ (v n) hP hd.1 hd.2)
  classical
  let u (n : ℕ) : ℝ → Phase (Grid n) :=
    if e : ∃ w, R n w then Classical.choose e else v n
  have sol : ∀ᶠ n in atTop, R n (u n) := by
    filter_upwards [ex] with n hn
    simp only [u, dif_pos hn]
    exact Classical.choose_spec hn
  refine ⟨C,u,hC,sol,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hlim : Tendsto (fun n => C*spacing n^2) atTop (𝓝 0) := by
    simpa using (spacing_limit.pow 2).const_mul C
  filter_upwards [sol,hlim.eventually (gt_mem_nhds hε)] with n hr hs t ht
  rw [Real.dist_eq, zero_sub, abs_neg, rms, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact lt_of_le_of_lt (hr.accuracy t ht) hs

#print axioms grid_volume
#print axioms torus_limit
end EMKG.Full
