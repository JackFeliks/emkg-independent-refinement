import TorusSecant
import TorusJoint

/-! Spatial derivatives of every order at the same time.
A finite-dimensional chain rule transports finite joint regularity
of an entire spatial hierarchy without losing one time derivative. -/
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

def sliceLine (z : SpaceTime) (i : Axis) (h : ℝ) : SpaceTime :=
  (z.1,z.2 + Pi.single i h)

theorem sliceLine_zero (z : SpaceTime) (i : Axis) : sliceLine z i 0 = z := by
  simp [sliceLine]

def Tower (r : ℝ) (U : List Axis → SpaceTime → E) : Prop :=
  ∀ (w : List Axis) (i : Axis) (z : SpaceTime), z ∈ strip r →
    HasDerivAt (fun h => U w (sliceLine z i h)) (U (i::w) z) 0

def Level (r : ℝ) (k : ℕ) (U : List Axis → SpaceTime → E) : Prop :=
  ∀ w z, z ∈ strip r → ContDiffAt ℝ k (U w) z

def hierarchy (u : Family E) (w : List Axis) : SpaceTime → E :=
  out (derivGrid w u)

theorem UniformJets.tower [FiniteDimensional ℝ E] {u : Family E} (B : UniformJets r u) :
    Tower r (hierarchy u) := by
  intro w i z hz
  obtain ⟨C,p,H⟩ := (B.derivGrid w).taylor
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (div_pos hε p)] with h hh
  have P := H z.1 (Ioo_subset_Icc_self hz) z.2 (z.2 + Pi.single i h)
  rw [axis_sub z.2 i h (fun j => out (front j (Torus.derivGrid w u)) (z.1,z.2)),
    add_sub_cancel_left,Pi.norm_single] at P
  simp only [zero_add,sliceLine_zero]
  have Q : ‖h‖ * C < ε := (lt_div_iff₀ p).mp (by simpa [Metric.mem_ball] using hh)
  exact P.trans (by rw [sq,← mul_assoc,mul_comm C]; gcongr)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : List Axis → SpaceTime → E} {V : List Axis → SpaceTime → F}
variable {k : ℕ}

theorem Tower.attach (P : Tower r U) (i : Axis) :
    Tower r (fun w z => (U w z,U (w++[i]) z)) :=
  fun w j z hz => (P w j z hz).prodMk (P (w++[i]) j z hz)

theorem Level.attach (P : Level r k U) (i : Axis) :
    Level r k (fun w z => (U w z,U (w++[i]) z)) :=
  fun w z hz => (P w z hz).prodMk (P (w++[i]) z hz)

theorem Tower.input (P : Tower r U) :
    Tower r (fun w z => (U w z,fun i => U (w++[i]) z)) :=
  fun w j z hz => (P w j z hz).prodMk (hasDerivAt_pi.mpr fun i => P (w++[i]) j z hz)

theorem Level.input (P : Level r k U) :
    Level r k (fun w z => (U w z,fun i => U (w++[i]) z)) :=
  fun w z hz => (P w z hz).prodMk (contDiffAt_pi.mpr fun i => P (w++[i]) z hz)

/-- Differentiate the last direction first. The new input pairs the
original tower with its derivative, and the new map is the tangent map. -/
theorem Tower.transfer (Q : Tower r V) (w : List Axis) :
    ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      {W : List Axis → SpaceTime → D} (_ : Tower r W) (_ : Level r k W)
      (G : D → F), (∀ z ∈ strip r, ContDiffAt ℝ ∞ G (W [] z)) →
      (∀ z ∈ strip r, V [] z = G (W [] z)) →
      ∀ z ∈ strip r, ContDiffAt ℝ k (V w) z := by
  induction w using List.reverseRecOn generalizing V with
  | nil =>
    intro D _ _ W _ L G s eq z hz
    exact ((contDiffAt_infty.mp (s z hz) k).comp z
      (L [] z hz)).congr_of_eventuallyEq
        (eventually_of_mem ((strip_open r).mem_nhds hz) fun y hy => eq y hy)
  | append_singleton w i ih =>
    intro D _ _ W P L G s eq
    let J := fun p : D × D => fderiv ℝ G p.1 p.2
    have H : Tower r (fun v => V (v++[i])) := fun v j z hz => Q (v++[i]) j z hz
    have R (z : SpaceTime) (hz : z ∈ strip r) : ContDiffAt ℝ ∞ J (W [] z,W [i] z) := by
      have L₁ : ContDiffAt ℝ ∞ (@Prod.fst D D) (W [] z,W [i] z) := contDiffAt_fst
      exact (((s z hz).fderiv_right (m:=∞) (by simp)).comp (W [] z,W [i] z) L₁).clm_apply contDiffAt_snd
    have S (z : SpaceTime) (hz : z ∈ strip r) : V [i] z = J (W [] z,W [i] z) := by
      have A := P [] i z hz
      have B := (s z hz).differentiableAt (by simp)
      rw [← sliceLine_zero z i] at B
      have K := B.hasFDerivAt.comp_hasDerivAt 0 A
      have D0 : (fun h => G (W [] (sliceLine z i h))) = fun h => V [] (sliceLine z i h) :=
        funext fun h => (eq _ (show sliceLine z i h ∈ strip r from hz)).symm
      change HasDerivAt (fun h => G (W [] (sliceLine z i h))) _ 0 at K
      rw [D0,sliceLine_zero] at K
      exact (Q [] i z hz).unique K
    exact ih H (P.attach i) (L.attach i) J R S

#print axioms Tower.transfer
end EMKG.Full.Geometry.Charged.Jets.Torus
