import MagneticSampling
import GaussJoint

/-! Sharp initialization barrier in the observed RMS norm. A scalar
momentum correction may depend on both refinement indices. No lower
bound on the temporal truncation error is claimed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open Repair.Midpoint Repair.Midpoint.Gauge Subsidiary
open PositiveStep (observedRms jointError)

def changeMagneticMomentum (n : ℕ) (p : Grid n → Plane) : Phase (Grid n) :=
  let v := samplePhase magneticData n 0
  (v.1,v.2.1,v.2.2.1,p)

def magneticStartError (n : ℕ) : ℝ :=
  observedRms (moves n) (spacing n) (initialGrid 2 magneticData n - samplePhase magneticData n 0)

/-- Among exact Gauss data differing only in scalar momentum, the
orthogonal projection minimizes observed RMS on each grid. -/
theorem magnetic_optimal (n : ℕ) (p : Grid n → Plane)
    (ok : ∀ x, rawGauss 2 (changeMagneticMomentum n p) x = 0) :
    magneticStartError n ≤ observedRms (moves n) (spacing n)
      (changeMagneticMomentum n p - samplePhase magneticData n 0) := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact unit_correction_minimal (e := 2) (by norm_num)
    (samplePhase magneticData n 0) x rfl p (ok x)

/-- Every coefficient below the sharp one is eventually a strict
lower bound for all such corrections simultaneously. -/
theorem magnetic_optimal_eventually (c : ℝ) (hc : c < Real.sqrt (1/4608)) :
    ∀ᶠ n in atTop, ∀ p : Grid n → Plane,
      (∀ x, rawGauss 2 (changeMagneticMomentum n p) x = 0) →
      c * spacing n^2 < observedRms (moves n) (spacing n)
        (changeMagneticMomentum n p - samplePhase magneticData n 0) := by
  filter_upwards [magnetic_rms_ratio.eventually (lt_mem_nhds hc)] with n hn
  intro p ok
  have pos : 0 < spacing n := Repair.ProductWords.step_pos _
  exact ((lt_div_iff₀ (pow_pos pos 2)).mp hn).trans_le (magnetic_optimal n p ok)

/-- Send the temporal count to infinity first at each fixed spatial
index, then use the exact limit of the initial spatial error. -/
theorem magnetic_joint_lower {T C : ℝ}
    (upper : ∀ᶠ n in atTop, ∀ᶠ N in atTop, magneticStartError n ≤ jointError T C (n,N)) :
    Real.sqrt (1/4608) ≤ C := by
  apply le_of_tendsto magnetic_rms_ratio
  filter_upwards [upper] with n hn
  have pos : 0 < spacing n := Repair.ProductWords.step_pos _
  apply (div_le_iff₀ (pow_pos pos 2)).mpr
  have kt : Tendsto (fun N : ℕ => T/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun N => jointError T C (n,N)) atTop (𝓝 (C * spacing n^2)) := by
    simpa only [jointError,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using
      (tendsto_const_nhds (x:=C)).mul
        ((tendsto_const_nhds (x:=spacing n^2)).add (kt.pow 2))
  exact ge_of_tendsto lim hn

theorem magnetic_momentum_joint_lower {T C : ℝ}
    (upper : ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∃ p : Grid n → Plane,
      (∀ x, rawGauss 2 (changeMagneticMomentum n p) x = 0) ∧
      observedRms (moves n) (spacing n) (changeMagneticMomentum n p -
        samplePhase magneticData n 0) ≤ jointError T C (n,N)) :
    Real.sqrt (1/4608) ≤ C := by
  apply magnetic_joint_lower (T:=T)
  filter_upwards [upper] with n hn
  filter_upwards [hn] with N hN
  obtain ⟨p,hp,le⟩ := hN
  exact (magnetic_optimal n p hp).trans le

/-- The lower bound applies to the actual projected branch because
its uniform estimate includes node zero. -/
theorem magnetic_branch_joint_lower {U : Region} {T C : ℝ} {f : Fields} {n₀ N₀ : ℕ}
    (eq : SliceEq f magneticData)
    (run : ∀ n ≥ n₀, ∀ N ≥ N₀,
      ProjectedBranch U 1 2 1 T magneticData f n N (jointError T C (n,N))) :
    Real.sqrt (1/4608) ≤ C := by
  apply magnetic_joint_lower (T:=T)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  filter_upwards [eventually_ge_atTop N₀] with N hN
  obtain ⟨x,ini,_,_,ctrl,_⟩ := run n hn N hN
  have start := (ctrl.1 0 (Nat.zero_le _)).1
  rw [ini,Nat.cast_zero,zero_mul,eq.samples] at start
  exact start

#print axioms magnetic_optimal
#print axioms magnetic_optimal_eventually
#print axioms magnetic_joint_lower
#print axioms magnetic_momentum_joint_lower
#print axioms magnetic_branch_joint_lower
end EMKG.Full.Geometry.Charged.Jets.Cauchy
