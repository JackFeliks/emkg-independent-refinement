import WaveSpike
import ChooseFinal

/-! The second centered remainder at the spike cannot be bounded by a
fixed StepBounds constant. The proof uses the observed increment test
and the rz component of the actual Hamiltonian readout. -/
noncomputable section
namespace EMKG.Full.Selector.Spike
open PositiveStep Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
open scoped Real
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {n : ℕ} {a h κ L k : ℝ}

def z (h : ℝ) (x : Phase (Grid n)) (p : Grid n) : ℝ :=
  (J (moves n) h p x).2.1.2.2.2 0 6

def test (h : ℝ) (x : Phase (Grid n)) : ℝ :=
  z h x (moves n 0 0) + z h x ((moves n 0).symm 0) - 2*z h x 0

theorem z_bound (x : Phase (Grid n)) (p : Grid n) : |z h x p| ≤ ‖J (moves n) h p x‖ := by
  let j := J (moves n) h p x
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (j.2.1.2.2.2 0) 6).trans
    ((norm_le_pi_norm j.2.1.2.2.2 0).trans ((norm_snd_le j.2.1.2.2).trans
      ((norm_snd_le j.2.1.2).trans ((norm_snd_le j.2.1).trans
        ((norm_fst_le j.2).trans (norm_snd_le j))))))

theorem test_add (x y : Phase (Grid n)) : test h (x+y) = test h x + test h y := by
  have add (p : Grid n) : z h (x+y) p = z h x p + z h y p := by
    unfold z
    rw [map_add]
    rfl
  unfold test
  rw [add,add,add]
  ring

theorem test_bound {x y : Phase (Grid n)} (hh : 0 < h) (sk : k ≤ h) (hL : 0 ≤ L)
    (b : StepBounds (moves n) h κ L k x y) : |test h x| ≤ 4*h*L := by
  have hm : |(2*h)⁻¹ * test h (mid y x)| ≤ L := b.1.rz 6 0 0
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2*h)⁻¹),inv_mul_le_iff₀ (by positivity)] at hm
  have dif (p : Grid n) : |z h (mid y x) p - z h x p| ≤ h*L/2 := by
    have d := (z_bound (h:=h) (y-x) p).trans ((b.2 p).trans (mul_le_mul_of_nonneg_right sk hL))
    have eq : z h (mid y x) p - z h x p = (1/2:ℝ) * z h (y-x) p := by
      unfold z
      rw [← show (J (moves n) h p (mid y x - x)).2.1.2.2.2 0 6 =
          (J (moves n) h p (mid y x)).2.1.2.2.2 0 6 - (J (moves n) h p x).2.1.2.2.2 0 6 by
        rw [map_sub]; rfl]
      rw [show mid y x - x = (1/2:ℝ) • (y-x) by unfold mid; module,map_smul]
      rfl
    rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [d]
  have dp := abs_le.mp (dif (moves n 0 0))
  have dm := abs_le.mp (dif ((moves n 0).symm 0))
  have dz := abs_le.mp (dif 0)
  unfold test at *
  apply abs_le.mpr
  constructor <;> linarith only [dp.1,dp.2,dm.1,dm.2,dz.1,dz.2,(abs_le.mp hm).1,(abs_le.mp hm).2]

theorem test_spike (hn : 0 < n) (ha : 0 ≤ a) (hh : 0 < h) :
    2*a*h ≤ test h (spike n h a) := by
  let T := moves n 0
  have ht : T 0 ≠ 0 := by
    intro ht
    have he := congrFun ht 0
    haveI : Fact (1 < n+1) := ⟨by omega⟩
    simp [T,moves,Repair.ProductWords.axis] at he
  have hr : T.symm 0 ≠ 0 := fun e => ht ((Equiv.symm_apply_eq _).mp e).symm
  let q := fun p => bump n h a p 6
  have form (p : Grid n) : z h (spike n h a) p =
      (2*h)⁻¹ * (q (T p) + q (T.symm p) - 2*q p) := rfl
  have qz (p : Grid n) (hp : p ≠ 0) : q p = 0 := by simp [q,bump,hp]
  have q0 : q 0 = a*h^2 := by simp [q,bump]
  have nn (p : Grid n) : 0 ≤ q p := by
    by_cases hz : p = 0
    · rw [hz,q0]; positivity
    · rw [qz _ hz]
  have pos (p : Grid n) (hp : p ≠ 0) : 0 ≤ z h (spike n h a) p := by
    rw [form,qz p hp, mul_zero,sub_zero]
    exact mul_nonneg (by positivity) (add_nonneg (nn _) (nn _))
  have center : z h (spike n h a) 0 = -(a*h) := by
    rw [form,qz _ ht,qz _ hr,q0]
    field_simp
    ring
  unfold test
  rw [center]
  linarith only [pos _ ht,pos _ hr]

#print axioms test_bound
#print axioms test_spike
end EMKG.Full.Selector.Spike


/-! A single family of RMS-admissible starts, fixed before the putative
uniform constant. Its amplitude is h^(3/2) in the lapse and O(√h)
in the observed jet. Exact updates exist in the chart, yet none can
satisfy the uniform StepBounds at the very first step for 0 < k ≤ h. -/
noncomputable section
namespace EMKG.Full.Selector.Spike
open PositiveStep Relative Repair.JetVariation Filter
open Repair.Midpoint (mid)
open scoped Real Topology
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {n : ℕ} {a h κ L k : ℝ}

def amplitude (n : ℕ) : ℝ := (Real.sqrt (spacing n))⁻¹

def seed (x : Phase (Grid n)) : Phase (Grid n) :=
  if test (spacing n) x < -(amplitude n * spacing n) then x
  else x + spike n (spacing n) (amplitude n)

theorem seed_close (x : Phase (Grid n)) (hs : spacing n ≤ 1) :
    observedRms (moves n) (spacing n) (seed x - x) ≤ (spacing n)^2 := by
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  unfold seed
  split
  · rw [sub_self,observed_sq_iff _ _ _ (sq_nonneg _)]
    simp
    positivity
  · rw [add_sub_cancel_left]
    apply rms (by unfold amplitude; positivity) hs
    rw [amplitude,inv_pow,Real.sq_sqrt hh.le,mul_assoc,inv_mul_cancel₀ hh.ne',mul_one]
    exact (show (28:ℝ) ≤ (2*3)^3 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 3)

theorem seed_large (x : Phase (Grid n)) (hn : 0 < n) :
    amplitude n * spacing n ≤ |test (spacing n) (seed x)| := by
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have bd := test_spike hn (show 0 ≤ amplitude n by unfold amplitude; positivity) hh
  unfold seed
  split
  · rename_i h
    exact (show amplitude n * spacing n ≤ -test (spacing n) x by linarith only [h]).trans
      (neg_le_abs _)
  · rename_i h
    rw [test_add]
    apply le_trans _ (le_abs_self _)
    linarith only [h,bd]

/-- The obstruction is quantitative and independent of the choice of endpoint. -/
theorem necessary_size {x y : Phase (Grid n)} (hn : 0 < n) (hk : k ≤ spacing n)
    (hL : 0 ≤ L) (b : StepBounds (moves n) (spacing n) κ L k (seed x) y) :
    1/(4*Real.sqrt (spacing n)) ≤ L := by
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have le := (seed_large x hn).trans (test_bound hh hk hL b)
  have ht : amplitude n ≤ 4*L :=
    le_of_mul_le_mul_right (le.trans_eq (by ring)) hh
  have large := (div_le_iff₀ (Real.sqrt_pos.mpr hh)).mp
    (show 1/Real.sqrt (spacing n) ≤ 4*L by rw [one_div]; exact ht)
  exact (div_le_iff₀ (by positivity)).mpr (large.trans_eq (by ring))

#print axioms necessary_size

theorem seed_fails (κ L : ℝ) (hL : 0 ≤ L) :
    ∀ᶠ n in atTop, ∀ x y : Phase (Grid n), ∀ k ≤ spacing n,
      ¬ StepBounds (moves n) (spacing n) κ L k (seed x) y := by
  have lim : Tendsto (fun n => (4*L) * Real.sqrt (spacing n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(4*L))).mul spacing_limit.sqrt
  filter_upwards [eventually_gt_atTop 0,lim.eventually_lt_const zero_lt_one] with n hn small
  intro x y k hk b
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have gt : 4*L < amplitude n := by
    rw [amplitude,← one_div]
    exact (lt_div_iff₀ (Real.sqrt_pos.mpr hh)).mpr small
  have le := (seed_large x hn).trans (test_bound hh hk hL b)
  linarith only [mul_lt_mul_of_pos_right gt hh,le]

theorem exact_steps {U : Region} {κ e μ t : ℝ} {f : Fields}
    (E : EdgeChoiceRate U κ e μ t 1 f) (he : e ≠ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ L : ℝ, 0 ≤ L → ∀ᶠ n in atTop,
      let x₀ := seed (samplePhase f n 0)
      observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ (spacing n)^2 ∧
      ∀ (k : ℝ), 0 < k → k ≤ spacing n → ∀ (N : ℕ), 0 < N → (N:ℝ)*k ≤ t →
        (∃ x : ℕ → Phase (Grid n), x 0 = x₀ ∧
          (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
          (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
          ControlOnCells (moves n) (spacing n) k e (b*((spacing n)^2+k^2)) N x (samplePhase f n)) ∧
        ∀ y, ¬ StepBounds (moves n) (spacing n) κ L k x₀ y := by
  obtain ⟨η,δ,b,_,_,_,hη,hδ,hb,_,_,_,solve⟩ := edge_choice_common E he
  refine ⟨b,hb,?_⟩
  intro L hL
  filter_upwards [spacing_limit.eventually_lt_const hη,spacing_limit.eventually_lt_const hδ,
    spacing_limit.eventually_lt_const zero_lt_one,seed_fails κ L hL] with n hη' hδ' hs fail
  have start := seed_close (samplePhase f n 0) hs.le
  refine ⟨start,?_⟩
  intro k hk sk N _ time
  obtain ⟨_,_,_,_,run,_⟩ := solve n N k (seed (samplePhase f n 0)) hη'.le hk
    (sk.trans hδ'.le) time (by rw [one_mul]; exact start)
  exact ⟨run, fun y => fail _ y k sk⟩

#print axioms seed_fails
#print axioms exact_steps
end EMKG.Full.Selector.Spike


/-! The established curved magnetic example with the same initial
matter and momentum. A lapse-only perturbation respects the RMS budget,
Gauss and primary data. Exact tracks exist and have all the established
convergence properties. Every first-step endpoint fails a fixed uniform
StepBounds on fine grids when k ≤ h. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open Algebra Subsidiary

def roughMagnetic : Seed := fun n => Selector.Spike.seed (initialGrid 2 magneticData n)

theorem rough_parts (n : ℕ) :
    (roughMagnetic n).2 = (initialGrid 2 magneticData n).2 ∧
    (roughMagnetic n).1.2 = (initialGrid 2 magneticData n).1.2 := by
  unfold roughMagnetic Selector.Spike.seed
  split
  · exact ⟨rfl,rfl⟩
  · simp only [Prod.snd_add,Prod.fst_add,Selector.Spike.spike,add_zero,and_self]

theorem rough_magnetic :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = magneticSlice magneticExample 1 2 1 j) ∧
      ∀ t ∈ Ioc 0 T, MagneticSlab t f ∧ BranchLimit 1 2 1 t magneticData f roughMagnetic ∧
      ∀ L : ℝ, 0 ≤ L → ∀ᶠ n in atTop, ∀ᶠ N : ℕ in atTop,
        ∀ y, ¬ Selector.StepBounds (moves n) (spacing n) 1 L (t/N) (roughMagnetic n) y := by
  obtain ⟨init,R,f,hR,eq,slabs⟩ := curved_joint
  have S := (slabs R ⟨hR,le_rfl⟩).joined.actual
  obtain ⟨δ,hδ,start⟩ := short_near 4
  have cfg (x : Spatial) : f.X (0,x) = Length.flatX :=
    (congrArg (fun y => y.1.1) (S.eq x)).trans config_flat
  obtain ⟨T,hT,le,near⟩ := start hR S.regular S.periodic (flat_small 4 hδ.le cfg)
  have ig := (slabs R ⟨hR,le_rfl⟩).cells
  obtain ⟨unit,_⟩ := ig
  obtain ⟨B,hB,good⟩ := projected_start unit S.eq
  refine ⟨init,T,f,hT,eq,fun t ht => ?_⟩
  have m := slabs t ⟨ht.1,ht.2.trans le⟩
  obtain ⟨a⟩ := near t ht
  refine ⟨m,?_,?_⟩
  · refine (choice_joint (seed:=roughMagnetic) (by decide : 4 ≤ 4) one_ne_zero
      (by norm_num) m.joined.actual a (1+B) (by positivity) ?_).limit (by norm_num) m.joined.actual
    filter_upwards [good,spacing_limit.eventually_lt_const zero_lt_one] with n hn hs
    refine ⟨?_,?_,?_⟩
    · intro j
      unfold rawGauss
      rw [(rough_parts n).1]
      exact unit.exactGauss n j
    · unfold primaryMomentum
      rw [(rough_parts n).2]
      exact primary_initial S.eq (fun j => (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ j).2.1) 2 n
    · have err := observed_add (Selector.Spike.seed_close (initialGrid 2 magneticData n) hs.le) hn
      rw [sub_add_sub_cancel] at err
      exact err.trans_eq (by ring)
  · intro L hL
    filter_upwards [Selector.Spike.seed_fails 1 L hL] with n fail
    have lim : Tendsto (fun N : ℕ => t/(N:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hp : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
    filter_upwards [lim.eventually_lt_const hp] with N small
    exact fun y => fail _ y _ small.le

#print axioms rough_magnetic
end EMKG.Full.Geometry.Charged.Jets.Cauchy
