import GowdySpacetime
import HomogeneousADMDevelopment

/-! Locally rotationally symmetric Bianchi I in harmonic time. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Set Subsidiary
open scoped Matrix ContDiff Real Topology
abbrev State := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)
abbrev u (s : State) := s.1.1
abbrev y (s : State) := s.1.2
abbrev v (s : State) := s.2.1.1
abbrev w (s : State) := s.2.1.2
abbrev a (s : State) := s.2.2.1.1
abbrev E (s : State) := s.2.2.1.2
abbrev f (s : State) := s.2.2.2.1
abbrev p (s : State) := s.2.2.2.2
def m (s : State) := Real.exp (u s)
def R (s : State) := Real.exp (y s)
theorem m_pos (s : State) : 0 < m s := Real.exp_pos _
theorem R_pos (s : State) : 0 < R s := Real.exp_pos _
def electric (s : State) := m s ^ 2 * E s ^ 2
def interaction (e : ℝ) (s : State) := e^2 * R s ^ 2 * a s ^ 2 * f s ^ 2
def mass (μ : ℝ) (s : State) := μ^2 * m s ^ 2 * R s ^ 2 * f s ^ 2
def source (e μ : ℝ) (s : State) := p s ^ 2 + electric s + interaction e s + mass μ s
def constraint (κ e μ : ℝ) (s : State) := 2*v s*w s + w s ^ 2/2 - κ/2*source e μ s
def rhs (κ e μ : ℝ) (s : State) : State :=
  ((v s,w s),(κ/2*interaction e s + κ/4*(mass μ s - electric s),κ/2*(electric s + mass μ s)),
    (m s ^ 2*E s,-(e^2*R s ^ 2*a s*f s ^ 2)),(p s,-(R s ^ 2*(e^2*a s ^ 2+μ^2*m s ^ 2)*f s)))
def Sol (κ e μ : ℝ) (c : ℝ → State) (t : ℝ) : Prop :=
  HasDerivAt c (rhs κ e μ (c t)) t
def along (b : ℝ) : Spatial := ![b,0,0]
def moment (κ : ℝ) (s : State) : V := packInitial
  (Gowdy.diag3 (-w s/(κ*m s^2)) (-(v s+w s/2)/(κ*R s)) (-(v s+w s/2)/(κ*R s)),0,0)
def phase (κ : ℝ) (s : State) : CanonicalPoint :=
  ((Gowdy.config (m s) (R s),moment κ s),(along (a s),(f s,0)),(along (E s),(p s,0)))
def metric (c : ℝ → State) := Gowdy.Spacetime.metric4 (fun z => R (c z.1)) (fun z => m (c z.1))
def invMetric (c : ℝ → State) := Gowdy.Spacetime.inverse4 (fun z => R (c z.1)) (fun z => m (c z.1))
def connection (c : ℝ → State) := Subsidiary.leviCivita (metric c) (invMetric c)
def potential (c : ℝ → State) : OneForm := fun i z => if i = some 0 then a (c z.1) else 0
def scalar (c : ℝ → State) : Field := fun z => f (c z.1)
end EMKG.Full.Geometry.Charged
