import ChargedPredictor

/-! Contact of spacetime fields at the initial torus. Order n means
agreement of all normal coordinate time derivatives of index less than n. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter
open scoped ContDiff Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def dt (f : SpaceTime → V) (z : SpaceTime) := fderiv ℝ f z timeAxis
def D : ℕ → (SpaceTime → V) → SpaceTime → V
  | 0, f => f
  | n+1, f => D n (dt f)

def Contact (n : ℕ) (f g : SpaceTime → V) : Prop :=
  ∀ k < n, ∀ x : Spatial, D k f (0,x) = D k g (0,x)

def Flat (n : ℕ) (f : SpaceTime → V) : Prop :=
  ∀ k < n, ∀ x : Spatial, D k f (0,x) = 0

def flow (κ e μ : ℝ) (b : Fields) := euler (continuumFlux κ e μ b)

theorem smooth_dt {f : SpaceTime → V} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dt f) :=
  field_derivative_smooth hf timeAxis

theorem smooth_D {f : SpaceTime → V} (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (D n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih (smooth_dt hf)

theorem D_succ (n : ℕ) (f : SpaceTime → V) : D (n+1) f = dt (D n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (dt f)

theorem field_smooth {b : Fields} (h : RegularFields b) : ContDiff ℝ ∞ (fieldValue b) :=
  (h.X.prodMk h.P).prodMk (((contDiff_pi.mpr h.A).prodMk h.φ).prodMk ((contDiff_pi.mpr h.E).prodMk h.p))

theorem flow_smooth (κ e μ : ℝ) {b : Fields} (h : RegularFields b) :
    ContDiff ℝ ∞ (flow κ e μ b) := euler_smooth (continuumFlux_smooth κ e μ b h)

theorem dt_field {b : Fields} (h : RegularFields b) : dt (fieldValue b) = timeField b := by
  funext z
  obtain ⟨t,x⟩ := z
  have H : HasDerivAt (fun s : ℝ => (s,x)) timeAxis t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have G := ((field_smooth h).differentiable (by simp) (t,x)).hasFDerivAt
  have P := G.comp_hasDerivAt t H
  exact P.unique (field_value_derivative h x t)

end EMKG.Full.Geometry.Charged.Jets
