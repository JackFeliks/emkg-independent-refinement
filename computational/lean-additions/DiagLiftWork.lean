import ExactBridge
/-! Lift a homogeneous variational identity at zero potential to the full
lattice update. The test perturbation may vary arbitrarily across the grid. -/
noncomputable section
namespace EMKG.Branch
open EMKG.Full EMKG.Full.Geometry EMKG.Full.Geometry.Charged
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open EMKG.Full.Algebra ExactTest
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
variable {I : Type} [Fintype I]

private theorem lift_work (T : Shifts I) (h : ℝ) (σ : Bool)
    (a v : CanonicalPoint) (hd : 0 < (q a.1.1).det) (hn : 0 < N a.1.1)
    (ha : a.2.1.1 = 0)
    (hv : ∀ U : CanonicalPoint, HasDerivAt
      (fun r : ℝ => homogeneousH 3 1 (1/2) (a + r • U)) (pointOmega v U) 0)
    (w : Phase I) :
    orientedWork T h 3 1 (1/2) σ (fromSites (fun _ => a)) w =
      omega (fromSites (fun _ => v)) w := by
  unfold orientedWork
  simp only [obs_constant, oGrad_pair]
  rw [← map_sum, obs_sum, map_sum]
  have o := omega_fromSites (fun _ : I => v) (site w)
  rw [from_site] at o
  rw [o]
  apply Finset.sum_congr rfl
  intro x _
  rw [← oGrad_pair]
  exact (local_work 3 1 (1/2) (step h σ) a (site w x) hd hn ha).unique (hv _)

theorem lift_canonical (T : Shifts I) (h : ℝ) (hh : h ≠ 0)
    (a v : CanonicalPoint) (hd : 0 < (q a.1.1).det) (hn : 0 < N a.1.1)
    (ha : a.2.1.1 = 0)
    (hv : ∀ U : CanonicalPoint, HasDerivAt
      (fun r : ℝ => homogeneousH 3 1 (1/2) (a + r • U)) (pointOmega v U) 0) :
    Relative.Canonical (Full.H T h 3 1 (1/2)) omega
      (fromSites (fun _ => a)) (fromSites (fun _ => v)) := by
  intro w
  have D := oriented_variation T h 3 1 (1/2) hh one_ne_zero
    (fromSites (fun _ => a)) w (fun _ => hd) (fun _ => hn)
  rw [lift_work _ _ _ a v hd hn ha hv, lift_work _ _ _ a v hd hn ha hv,
    show ∀ x : ℝ, (x+x)/2 = x from fun x => by ring] at D
  exact D

theorem lift_update (n : ℕ) {k : ℝ} (hk : k ≠ 0)
    (a : CanonicalPoint) (hd : 0 < (q a.1.1).det) (hn : 0 < N a.1.1)
    (ha : a.2.1.1 = 0)
    (hv : ∀ U : CanonicalPoint, HasDerivAt
      (fun r : ℝ => homogeneousH 3 1 (1/2) (a + r • U))
      (pointOmega ((2/k) • (a - ExactTest.node 1 0)) U) 0) :
    ∃ y : Phase (Grid n), PositiveStep.Update (moves n) (spacing n) 3 1 (1/2) k
      (ExactTest.lattice n 0 0) y ∧
      (∀ z, Physical.N (site y z).1.1 = 2*N a.1.1 - 1) ∧
      (∀ z, site y z = (2 : ℝ) • a - ExactTest.node 1 0) := by
  let lift := fun c : CanonicalPoint => fromSites (fun _ : Grid n => c)
  let x := ExactTest.node 1 0
  let v := (2/k) • (a - x)
  let y := (2 : ℝ) • a - x
  have ini : ExactTest.lattice n 0 0 = lift x := by
    unfold ExactTest.lattice
    rw [show ExactTest.scale 0 = 1 by norm_num [ExactTest.scale]]
  have diff : y - x = k • v := by
    rw [show v = (2/k) • (a-x) from rfl, smul_smul,
      show k*(2/k) = 2 by field_simp]
    unfold y
    module
  have midpoint : mid y x = a := by
    unfold mid y
    module
  rw [ini]
  refine ⟨lift y, ⟨lift v, congrArg lift diff, ?_⟩, ?_, fun _ => rfl⟩
  · have m : mid (lift y) (lift x) = lift a := congrArg lift midpoint
    rw [m]
    exact lift_canonical (moves n) (spacing n) (Repair.ProductWords.step_pos _).ne'
      a v hd hn ha hv
  · intro z
    change 2*N a.1.1 - N x.1.1 = _
    rw [show N x.1.1 = 1 by change 1 + 3*(0:ℝ)/2 = 1; norm_num]

end EMKG.Branch
