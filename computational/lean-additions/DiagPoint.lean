import DiagIso
import DiagCanonical
import ExactBridge
noncomputable section
namespace EMKG.Branch
open EMKG.Full EMKG.Full.Geometry EMKG.Full.Geometry.Charged
open Physical ScalarVariation Gowdy Hamilton Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576


def pointD (a m n s φ p : ℝ) : CanonicalPoint :=
  ((diagPack a a a n,diagPack m m m s),(along 0,(φ,0)),(along 0,(p,0)))

theorem iso_canonical {k n b : ℝ} (hk : 0 < k) (hn : 1/2 < n) (hl : -1 < b)
    (hu : b < 1) (h : Iso k n b) :
    ∃ m s φ p, CanonicalStage k n (fun _ => 1/(1-b)) (fun _ => m) s φ p := by
  let q : Triple := fun _ => 1/(1-b)
  obtain ⟨_,hq,H,r,φ,w,a⟩ := iso_diagonal hk hn hl hu h
  have hn' : 0 < n := by linarith
  have hH (i : Fin 3) : H i = H 0 := by
    exact mul_left_cancel₀ (by positivity : 2*(k*n/2) ≠ 0)
      ((a.metric i).symm.trans (a.metric 0))
  have he : fromH q H r = fun _ => fromH q H r 0 := by
    funext i
    dsimp [fromH, momD]
    rw [hH i]
  refine ⟨fromH q H r 0,fromR n q r,φ,diagV q*w,?_⟩
  rw [← he]
  apply (canonical_stage_iff hn hq).mpr
  rw [cH_fromH hn hq, cR_fromR hn hq, cW_fromW hq]
  exact a

def trD (X : V) := q X 0 0 + q X 1 1 + q X 2 2

def volD (a : ℝ) := Real.sqrt (a*a*a)

theorem detD (a n : ℝ) : (q (diagPack a a a n)).det = a*a*a := by
  simp [diag3, Matrix.det_diagonal, Fin.prod_univ_three]

theorem volD_pos {a : ℝ} (ha : 0 < a) : 0 < volD a := Real.sqrt_pos.mpr (by positivity)

end EMKG.Branch
