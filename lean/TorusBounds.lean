import TorusJet
import SmoothCompact

/-! The precise bounds used to take the limit of finite-dimensional flows. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {r : ℝ} {K : Set E} {d : Spatial → E}

abbrev Family (E : Type) := ∀ n : ℕ, ℝ → Grid n → E

def derivGrid (w : List Axis) (u : Family E) : Family E :=
  fun n t => jet n w (u n t)

def rate (A : E → Axis → E → E) (g : E → E) (u : Family E) : Family E :=
  fun n t => rhs n A g (u n t)

def UniformJets (r : ℝ) (u : Family E) : Prop :=
  ∀ w : List Axis, ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc (-r) r →
    ∀ x, ‖jet n w (u n t) x‖ ≤ M

structure Grids (r : ℝ) (K : Set E) (A : E → Axis → E → E)
    (g : E → E) (d : Spatial → E) (u : Family E) : Prop where
  pos : 0 < r
  compact : IsCompact K
  initial : ∀ n, u n 0 = sample n d
  equation : ∀ n t, t ∈ Icc (-r) r → Evolves n A g (u n) t
  values : ∀ n t, t ∈ Icc (-r) r → ∀ x, u n t x ∈ K
  bounded : UniformJets r u
  speeds : UniformJets r (rate A g u)

def strip (r : ℝ) : Set SpaceTime := {z | z.1 ∈ Ioo (-r) r}

theorem strip_open (r : ℝ) : IsOpen (strip r) := isOpen_Ioo.preimage continuous_fst

variable {u : Family E}

theorem UniformJets.derivGrid (B : UniformJets r u) (w : List Axis) :
    UniformJets r (Torus.derivGrid w u) := by
  intro v
  simpa only [Torus.derivGrid,jet_append] using B (v ++ w)

theorem UniformJets.uniform (B : UniformJets r u) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc (-r) r →
    (∀ x, ‖u n t x‖ ≤ M) ∧ (∀ i x, ‖delta n i (u n t) x‖ ≤ M) ∧
    ∀ i j x, ‖delta n i (delta n j (u n t)) x‖ ≤ M := by
  choose L p h using B
  let S : Axis → ℝ := fun i => L [i] + ∑ j : Axis, L [i,j]
  have Si (i : Axis) : 0 ≤ ∑ j : Axis, L [i,j] := Finset.sum_nonneg fun _ _ => (p _).le
  have P (i) : 0 ≤ S i := add_nonneg (p _).le (Si i)
  have D (i) : S i ≤ ∑ j, S j := Finset.single_le_sum (f:=S) (fun j _ => P j) (Finset.mem_univ i)
  have T : 0 ≤ ∑ j, S j := Finset.sum_nonneg fun _ _ => P _
  refine ⟨L [] + ∑ i, S i,add_pos_of_pos_of_nonneg (p _) T,?_⟩
  intro n t H
  refine ⟨fun x => (h [] n t H x).trans (le_add_of_nonneg_right T),fun i x =>
    (h [i] n t H x).trans ((le_add_of_nonneg_right (Si i)).trans ((D i).trans
      (le_add_of_nonneg_left (p _).le))),?_⟩
  intro i j x
  have Q : L [i,j] ≤ ∑ l : Axis, L [i,l] :=
    Finset.single_le_sum (f:=fun l => L [i,l]) (fun l _ => (p _).le) (Finset.mem_univ j)
  exact (h [i,j] n t H x).trans (Q.trans ((le_add_of_nonneg_left (p _).le).trans
    ((D i).trans (le_add_of_nonneg_left (p _).le))))

theorem Grids.deriv (V : Grids r K A g d u) (w : List Axis) (n : ℕ) (t : ℝ)
    (h : t ∈ Icc (-r) r) (x : Grid n) :
    HasDerivAt (fun s => derivGrid w u n s x) (derivGrid w (rate A g u) n t x) t :=
  hasDerivAt_pi.mp (jet_deriv (V.equation n t h) w) x

end EMKG.Full.Geometry.Charged.Jets.Torus
