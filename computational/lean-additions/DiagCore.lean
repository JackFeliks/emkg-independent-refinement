import BranchCore

/-! Fixed-data homogeneous diagonal implicit midpoint system.

All entries are stage values, so the endpoint is twice this stage minus
the fixed initial datum qᵢ=N=1, πᵢ=−1/3, s=p=0, φ=2.  For V=√(Π qᵢ),
write Hᵢ = q̇ᵢ/(2Nqᵢ), θ=ΣHᵢ, r=3Ns/V, w=p/V.  The Legendre map is
qᵢπᵢ/V=(Hᵢ−θ−r/2)/3.  Dividing the Lagrangian by NV gives the four
terms below.  This change of coordinates is invertible on the positive
domain, with no division by the step size. -/

noncomputable section
namespace EMKG.Branch

abbrev Triple := Fin 3 → ℝ
def diagV (q : Triple) : ℝ := Real.sqrt (q 0*q 1*q 2)
def thetaD (H : Triple) : ℝ := H 0 + H 1 + H 2
def gravD (H : Triple) : ℝ := ((H 0)^2 + (H 1)^2 + (H 2)^2 - (thetaD H)^2)/3
def lagD (H : Triple) (r φ w : ℝ) : ℝ := gravD H + r^2/6 + w^2/2 - φ^2/8
def scaleD (H : Triple) (r φ w : ℝ) : ℝ :=
  gravD H + r^2/2 + w^2/2 + φ^2/8 + r * thetaD H/3
def momD (H : Triple) (r : ℝ) (i : Fin 3) : ℝ := (H i - thetaD H - r/2)/3

/-- Ten stage equations in regular coordinates with x=kN/2.
The last two rows are the lapse and metric momentum equations. -/
structure DStage (x N : ℝ) (q H : Triple) (r φ w : ℝ) : Prop where
  metric : ∀ i, 1 - 1/q i = 2*x*H i
  lapse : 1 - 1/N = x*(thetaD H+r)
  scalar : φ = 2+x*w
  matter : w = -x*φ/4
  primary : r/3 = -x * scaleD H r φ w
  momentum : ∀ i, momD H r i * (1+2*x*H i) + q i/(3*diagV q) = x*lagD H r φ w/2

def Diagonal (k N : ℝ) (q : Triple) : Prop :=
  1/2 < N ∧ (∀ i, 1/2 < q i) ∧ ∃ H r φ w, DStage (k*N/2) N q H r φ w

theorem diagonal_bounds {k N q} (h : Diagonal k N q) : 1/2 < N ∧ ∀ i, 1/2 < q i :=
  ⟨h.1,h.2.1⟩

theorem diagV_pos {q : Triple} (hq : ∀ i, 1/2 < q i) : 0 < diagV q := by
  have hp (i) : 0 < q i := by linarith [hq i]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (hp _) (hp _)) (hp _))

def diagCoeff (k N : ℝ) (q : Triple) (i j : Fin 3) : ℝ :=
  1/N - ((1-1/q 0)+(1-1/q 1)+(1-1/q 2))/2 + (1-1/q i)+(1-1/q j)+
    k*N*q i*q j/Real.sqrt (q 0*q 1*q 2)

end EMKG.Branch
