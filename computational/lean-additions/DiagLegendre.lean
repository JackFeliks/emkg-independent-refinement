import DiagCore

/-! The Legendre change of coordinates used by the homogeneous diagonal test. -/

noncomputable section
namespace EMKG.Branch

def cR (N : ℝ) (q : Triple) (s : ℝ) : ℝ := 3*N*s/diagV q

def cB (N : ℝ) (q π : Triple) (s : ℝ) : Triple :=
  fun i => 3*(q i*π i + N*s/2)/diagV q

def cH (N : ℝ) (q π : Triple) (s : ℝ) : Triple :=
  fun i => cB N q π s i - thetaD (cB N q π s)/2

def cW (q : Triple) (p : ℝ) : ℝ := p/diagV q

def fromH (q H : Triple) (r : ℝ) : Triple := fun i => diagV q * momD H r i/q i

def fromR (N : ℝ) (q : Triple) (r : ℝ) : ℝ := diagV q*r/(3*N)

theorem cH_momentum (N : ℝ) (q π : Triple) (s : ℝ) (i : Fin 3) :
    momD (cH N q π s) (cR N q s) i = q i*π i/diagV q := by
  have he : thetaD (cH N q π s) = -thetaD (cB N q π s)/2 := by
    dsimp [cH, thetaD]
    ring
  unfold momD
  rw [he]
  change ((cB N q π s i - thetaD (cB N q π s) / 2) - -thetaD (cB N q π s) / 2 -
    cR N q s / 2) / 3 = _
  dsimp [cB, cR]
  ring

theorem cH_fromH {N : ℝ} {q : Triple} (hn : 1/2 < N) (hq : ∀ i, 1/2 < q i)
    (H : Triple) (r : ℝ) : cH N q (fromH q H r) (fromR N q r) = H := by
  have hN : 0 < N := by linarith
  have hv := diagV_pos hq
  have e (i) : cB N q (fromH q H r) (fromR N q r) i = H i - thetaD H := by
    have hi : 0 < q i := by linarith [hq i]
    dsimp [cB, fromH, fromR, momD]
    field_simp
    ring
  funext i
  dsimp [cH, thetaD]
  rw [e i, e 0, e 1, e 2]
  unfold thetaD
  ring

theorem cR_fromR {N : ℝ} {q : Triple} (hn : 1/2 < N) (hq : ∀ i, 1/2 < q i)
    (r : ℝ) : cR N q (fromR N q r) = r := by
  have hN : 0 < N := by linarith
  have hv := diagV_pos hq
  dsimp [cR, fromR]
  field_simp

theorem cW_fromW {q : Triple} (hq : ∀ i, 1/2 < q i) (w : ℝ) :
    cW q (diagV q*w) = w := by
  have hv := diagV_pos hq
  dsimp [cW]
  field_simp

end EMKG.Branch
