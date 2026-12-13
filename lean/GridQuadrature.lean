import PositiveChord
import JetStep
import LocalCoupled

/-! A sum of local quadrature defects. The pointwise observation bound
on both secant velocities is essential to this version of the argument. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative
open scoped Topology
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem admissible_open : IsOpen {j : Jet | Domain j} := by
  let X := fun j : Jet => j.2.1.1
  have hx (j : Jet) : ContDiffAt ℝ 1 X j := contDiffAt_id.snd.fst.fst
  have hd : Continuous (fun j => (Physical.q (X j)).det) :=
    continuous_iff_continuousAt.mpr fun j =>
      (Physical.cd_det (M:=fun t => Physical.q (X t)) (Physical.cd_q (hx j))).continuousAt
  have hn : Continuous (fun j => Physical.N (X j)) :=
    continuous_iff_continuousAt.mpr fun j => (Physical.cd_N (hx j)).continuousAt
  exact (isOpen_lt continuous_const hd).inter (isOpen_lt continuous_const hn)

theorem local_chord (U : Region) (κ e μ K W : ℝ) :
    let g := localEnergy κ e μ K W
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a ∈ U.S ×ˢ U.S, ∀ b ∈ U.S ×ˢ U.S,
      |g b - g a - fderiv ℝ g (chord a b (1/2)) (b-a)| ≤
        R * ‖b-a‖ * (‖gap a‖^2 + ‖gap b‖^2) := by
  intro g
  apply midpoint_estimate U.hc U.hv
  · intro p hp
    exact localEnergy_smooth κ e μ K W p (U.hs _ hp.1) (U.hs _ hp.2)
  intro j hj
  exact Filter.Eventually.mono (admissible_open.mem_nhds (U.hs j hj))
    (fun z hz => localEnergy_fderiv κ e μ K W z hz)

variable {G : Type} [Fintype G] (T : Shifts G) (h κ e μ K W : ℝ)

theorem val_sum (x u : Phase G) :
    val T h κ e μ K W x u = ∑ i, localEnergy κ e μ K W (jetPair T h x u i) :=
  coupled_eq T h κ e μ (fun _ => x) (fun _ => u) K W 0

def localPower (x u a d : Phase G) (i : G) : ℝ :=
  fderiv ℝ (localEnergy κ e μ K W) (jetPair T h x u i) (J T h i a, J T h i d)

theorem sum_power (U : Region) (x u a d : Phase G)
    (hx : Inside T h U x) (hu : Inside T h U u) :
    HasDerivAt (fun s => val T h κ e μ K W (line x a s) (line u d s))
      (∑ i, localPower T h κ e μ K W x u a d i) 0 := by
  simp_rw [val_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have s := localEnergy_smooth κ e μ K W (jetPair T h x u i)
    (U.hs _ (hx i)) (U.hs _ (hu i))
  have eq : jetPair T h (line x a 0) (line u d 0) i = jetPair T h x u i := by
    simp only [line, zero_smul, add_zero]
  exact (s.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (jetPair_deriv T h x u a d i) eq.symm

theorem grid_quadrature (U : Region) (κ e μ K W L : ℝ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {I : Type} [Fintype I] (R : Shifts I) (h k : ℝ)
      (x y u v a d : Phase I) (p : ℝ),
      0 ≤ k → Inside R h U x → Inside R h U y → Inside R h U u → Inside R h U v →
      y-x = k • a → v-u = k • d →
      (∀ i, ‖J R h i a‖ ≤ L) → (∀ i, ‖J R h i d‖ ≤ L) →
      HasDerivAt (fun s => val R h κ e μ K W (line (mid y x) a s) (line (mid v u) d s)) p 0 →
      |val R h κ e μ K W y v - val R h κ e μ K W x u - k*p| ≤
        k*Q*(defectSq R h (x-u) + defectSq R h (y-v)) := by
  obtain ⟨C,hC,est⟩ := local_chord U κ e μ K W
  refine ⟨C*|L|,by positivity,?_⟩
  intro I _ R h k x y u v a d p hk hx hy hu hv dy dv fa fd hp
  have power := sum_power R h κ e μ K W U (mid y x) (mid v u) a d
    (inside_mid R h U x y hx hy) (inside_mid R h U u v hu hv)
  rw [hp.unique power, val_sum, val_sum]
  unfold defectSq mass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have c := est (jetPair R h x u i) ⟨hx i,hu i⟩ (jetPair R h y v i) ⟨hy i,hv i⟩
  have j : chord (jetPair R h x u i) (jetPair R h y v i) (1/2) =
      jetPair R h (mid y x) (mid v u) i := (jetPair_mid R h x y u v i).symm
  rw [j, jetPair_step R h x y u v a d k i dy dv, map_smul, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hk, gap, gap, jetPair_norm, jetPair_norm] at c
  apply c.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have f : ‖(J R h i a, J R h i d)‖ ≤ |L| := by
    rw [Prod.norm_mk]
    exact (max_le (fa i) (fd i)).trans (le_abs_self _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f hk) hC).trans_eq (by ring)

#print axioms admissible_open
#print axioms local_chord
#print axioms val_sum
#print axioms sum_power
#print axioms grid_quadrature
end EMKG.Full.PositiveStep
