import DiagLiftSite
import DiagVar

/-! Every solution of the reduced isotropic equations inside the positive
endpoint range gives an admissible solution of the original midpoint update.
There is no bound here on the distance from the input. -/
noncomputable section
namespace EMKG.Branch
open EMKG.Full EMKG.Full.Geometry EMKG.Full.Geometry.Charged
open Physical EMKG.Full.Algebra
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576

theorem iso_update_admissible (n : ℕ) {k N b : ℝ} (hk : 0 < k) (hn : 1/2 < N)
    (hl : -1 < b) (hu : b < 1) (h : Iso k N b) :
    ∃ y : Phase (Grid n), PositiveStep.Update (moves n) (spacing n) 3 1 (1/2) k
      (ExactTest.lattice n 0 0) y ∧
      (∀ z, Physical.N (site y z).1.1 = 2*N - 1) ∧
      (∀ z, (site y z).1.1 ∈ admissibleConfigs) := by
  obtain ⟨m,s,φ,p,hc⟩ := iso_canonical hk hn hl hu h
  have ha : 1/2 < 1/(1-b) := (lt_div_iff₀ (by linarith : 0 < 1-b)).mpr (by linarith)
  exact point_update n hk.ne' ha hn (iso_variation (by linarith) hc hk.ne')

theorem iso_update (n : ℕ) {k N b : ℝ} (hk : 0 < k) (hn : 1/2 < N)
    (hl : -1 < b) (hu : b < 1) (h : Iso k N b) :
    ∃ y : Phase (Grid n), PositiveStep.Update (moves n) (spacing n) 3 1 (1/2) k
      (ExactTest.lattice n 0 0) y ∧ ∀ z, Physical.N (site y z).1.1 = 2*N - 1 := by
  obtain ⟨y,hupdate,hN,_⟩ := iso_update_admissible n hk hn hl hu h
  exact ⟨y,hupdate,hN⟩

end EMKG.Branch
