import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
Midpoint identities for the repaired EMKG discretization.

The charge uses the two real components and the electric field uses a
linear divergence at a chosen vertex. The energy space below can be the
differentiated array list with its frozen positive inner product. The
scheme-specific spatial and Taylor bounds appear as explicit hypotheses.
-/

noncomputable section

namespace Repair.Midpoint

open scoped RealInnerProductSpace

/-- Arithmetic midpoint in the lift. -/
def mid {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) : V :=
  (1 / 2 : ℝ) • (a + b)

section Gauss

/-- Positive-tail electric arrays. Each component has its own backward shift. -/
def backwardDiv {ι : Type*} (back : Fin 3 → ι → ι) (x : ι) (h : ℝ) :
    (Fin 3 → ι → ℝ) →ₗ[ℝ] ℝ where
  toFun E := ∑ i, (E i x - E i (back i x)) / h
  map_add' E F := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' c E := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

abbrev Plane := ℝ × ℝ

/-- The state projected to all electric entries and the two scalar slots
at a single vertex, in the order (E,p,φ). -/
abbrev Local (X : Type*) := X × Plane × Plane

/-- The signed pairing p · Jφ for J(a,b) = (−b,a). -/
def charge (p φ : Plane) : ℝ := p.2 * φ.1 - p.1 * φ.2

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable (D : X →ₗ[ℝ] ℝ) (e : ℝ)

def gauss (y : Local X) : ℝ := D y.1 + e * charge y.2.1 y.2.2

def gaussRate (b : Local X) : Local X →ₗ[ℝ] ℝ where
  toFun v := D v.1 + e * (charge v.2.1 b.2.2 + charge b.2.1 v.2.2)
  map_add' v w := by simp [charge]; ring
  map_smul' c v := by simp [charge]; ring

/-- Exact polynomial along an arbitrary canonical perturbation. -/
theorem gaussQuadratic (b v : Local X) (t : ℝ) :
    gauss D e (b + t • v) = gauss D e b + t * gaussRate D e b v +
      t ^ 2 * (e * charge v.2.1 v.2.2) := by
  simp [gauss, gaussRate, charge]
  ring

/-- The claimed rate is the actual directional derivative at the vertex. -/
theorem gaussDirectionalDerivative (b v : Local X) :
    HasDerivAt (fun t : ℝ => gauss D e (b + t • v)) (gaussRate D e b v) 0 := by
  simp_rw [gaussQuadratic, pow_two]
  have hid := hasDerivAt_id' (0 : ℝ)
  have hc := hasDerivAt_const (0 : ℝ) (gauss D e b)
  have h := (hc.add (hid.mul_const (gaussRate D e b v))).add
    ((hid.fun_mul hid).mul_const (e * charge v.2.1 v.2.2))
  simpa only [Pi.add_apply, one_mul, mul_zero, zero_mul, zero_add, add_zero] using! h

/-- There is no remainder when testing a quadratic increment at its midpoint. -/
theorem gaussSecant (a b : Local X) :
    gauss D e b - gauss D e a = gaussRate D e (mid b a) (b - a) := by
  simp [gauss, gaussRate, mid, charge]
  ring

/-- A midpoint itself need not satisfy the endpoint constraint. -/
theorem gaussAtMidpoint (a b : Local X) :
    gauss D e (mid b a) = (gauss D e b + gauss D e a) / 2 -
      e / 4 * charge (b.2.1 - a.2.1) (b.2.2 - a.2.2) := by
  simp [gauss, mid, charge]
  ring

/-- Off the implicit root, the drift is exactly the rate on the defect.
The only vector-field hypothesis is infinitesimal Gauss conservation. -/
theorem gaussResidual (a b f : Local X) (k : ℝ)
    (htangent : gaussRate D e (mid b a) f = 0) :
    gauss D e b - gauss D e a =
      gaussRate D e (mid b a) (b - a - k • f) := by
  rw [gaussSecant, map_sub _ (b - a) (k • f), map_smul, htangent, smul_zero, sub_zero]

theorem gaussConserved (a b f : Local X) (k : ℝ)
    (htangent : gaussRate D e (mid b a) f = 0) (hstep : b - a = k • f) :
    gauss D e b = gauss D e a := by
  apply sub_eq_zero.mp
  rw [gaussResidual D e a b f k htangent, hstep, sub_self, map_zero]

/-- At fixed incoming state, subtract the two exact midpoint readouts.
No electric derivative of the root difference occurs on the right. -/
theorem gaussTwoRoots (a b c : Local X)
    (hend : gauss D e b = gauss D e c) :
    gauss D e (mid b a) - gauss D e (mid c a) =
      -(e / 4) * (charge (b.2.1 - c.2.1) (b.2.2 - a.2.2) +
        charge (c.2.1 - a.2.1) (b.2.2 - c.2.2)) := by
  rw [gaussAtMidpoint, gaussAtMidpoint, hend]
  simp only [charge, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The corresponding rate estimate has only undifferentiated scalar factors. -/
theorem gaussKernelVariation (a b v : Local X) (hend : gaussRate D e b v = 0) :
    gaussRate D e (mid b a) v =
      -(e / 2) * (charge v.2.1 (b.2.2 - a.2.2) +
        charge (b.2.1 - a.2.1) v.2.2) := by
  simp [gaussRate, mid, charge] at hend ⊢
  linarith only [hend]

end Gauss

section Products

variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A nonlinear compatible slot has the form F(l)v. The four operators
are F at the two endpoints, F at the midpoint and F'(l_mid) Δl. -/
structure ProductStep (U W : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  plus : U →L[ℝ] W
  minus : U →L[ℝ] W
  center : U →L[ℝ] W
  slope : U →L[ℝ] W
  vp : U
  vm : U

namespace ProductStep

variable (x y : ProductStep U W)

def rp := x.plus - x.center - (1 / 2 : ℝ) • x.slope
def rm := x.minus - x.center + (1 / 2 : ℝ) • x.slope

def avgDefect := mid (x.plus x.vp) (x.minus x.vm) - x.center (mid x.vp x.vm)

def secantDefect := x.plus x.vp - x.minus x.vm -
  (x.center (x.vp - x.vm) + x.slope (mid x.vp x.vm))

theorem averageExpansion :
    x.avgDefect = (1 / 4 : ℝ) • (x.slope x.vp - x.slope x.vm) +
      (1 / 2 : ℝ) • (x.rp x.vp + x.rm x.vm) := by
  simp only [avgDefect, mid, rp, rm, map_smul, map_add, sub_apply,
    add_apply, smul_apply]
  module

theorem secantExpansion :
    x.secantDefect = x.rp x.vp - x.rm x.vm := by
  simp only [secantDefect, mid, rp, rm, map_smul, map_add, map_sub,
    sub_apply, add_apply,
    smul_apply]
  module

private theorem productError (F G : U →L[ℝ] W) (v w : U) (C t δ : ℝ)
    (hF : ‖F‖ ≤ C * t) (hdF : ‖F - G‖ ≤ C * t * δ)
    (hw : ‖w‖ ≤ C) (hdv : ‖v - w‖ ≤ C * δ) :
    ‖F v - G w‖ ≤ 2 * C ^ 2 * t * δ := by
  have hh : F v - G w = F (v - w) + (F - G) w := by
    rw [map_sub, sub_apply]
    module
  have h₁ := (F.le_of_opNorm_le hF (v - w)).trans
    (mul_le_mul_of_nonneg_left hdv ((norm_nonneg _).trans hF))
  have h₂ := ((F - G).le_of_opNorm_le hdF w).trans
    (mul_le_mul_of_nonneg_left hw ((norm_nonneg _).trans hdF))
  rw [hh]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

/-- Numerical and reference Taylor bounds, with δ representing d+τ.
There is no smallness requirement on the rough endpoint increment vp−vm. -/
structure TaylorBounds (C k δ : ℝ) : Prop where
  vp : ‖y.vp‖ ≤ C
  vm : ‖y.vm‖ ≤ C
  dvp : ‖x.vp - y.vp‖ ≤ C * δ
  dvm : ‖x.vm - y.vm‖ ≤ C * δ
  slope : ‖x.slope‖ ≤ C * k
  dslope : ‖x.slope - y.slope‖ ≤ C * k * δ
  rp : ‖x.rp‖ ≤ C * k ^ 2
  rm : ‖x.rm‖ ≤ C * k ^ 2
  drp : ‖x.rp - y.rp‖ ≤ C * k ^ 2 * δ
  drm : ‖x.rm - y.rm‖ ≤ C * k ^ 2 * δ

/-- The noncommutation of the compatible map with averaging costs one
factor of k. Its undivided secant error costs two factors of k. -/
theorem defectBounds (C k δ : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) (hδ : 0 ≤ δ)
    (h : x.TaylorBounds y C k δ) :
    ‖x.avgDefect - y.avgDefect‖ ≤ 3 * C ^ 2 * k * δ ∧
    ‖x.secantDefect - y.secantDefect‖ ≤ 4 * C ^ 2 * k ^ 2 * δ := by
  have hp := productError x.rp y.rp x.vp y.vp C (k ^ 2) δ h.rp h.drp h.vp h.dvp
  have hm := productError x.rm y.rm x.vm y.vm C (k ^ 2) δ h.rm h.drm h.vm h.dvm
  have sp := productError x.slope y.slope x.vp y.vp C k δ h.slope h.dslope h.vp h.dvp
  have sm := productError x.slope y.slope x.vm y.vm C k δ h.slope h.dslope h.vm h.dvm
  constructor
  · have heq : x.avgDefect - y.avgDefect =
        (1 / 4 : ℝ) • ((x.slope x.vp - y.slope y.vp) - (x.slope x.vm - y.slope y.vm)) +
        (1 / 2 : ℝ) • ((x.rp x.vp - y.rp y.vp) + (x.rm x.vm - y.rm y.vm)) := by
      rw [averageExpansion, averageExpansion]
      module
    rw [heq]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hs := (norm_sub_le _ _).trans (add_le_add sp sm)
    have hr := (norm_add_le _ _).trans (add_le_add hp hm)
    have hc := mul_nonneg (mul_nonneg (sq_nonneg C) (mul_nonneg hk (sub_nonneg.mpr hk'))) hδ
    linarith only [hs, hr, hc]
  · have heq : x.secantDefect - y.secantDefect =
        (x.rp x.vp - y.rp y.vp) - (x.rm x.vm - y.rm y.vm) := by
      rw [secantExpansion, secantExpansion]
      module
    rw [heq]
    exact (norm_sub_le _ _).trans ((add_le_add hp hm).trans (le_of_eq (by ring)))

end ProductStep

end Products

section Energy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Polarize before substituting the spatial operator. The error from using
the compatible midpoint z is paired with an undivided endpoint increment. -/
theorem polarizedStep (u v z L f : V) (k : ℝ)
    (hstep : v - u = k • (L + f)) :
    ‖v‖ ^ 2 - ‖u‖ ^ 2 = 2 * k * (⟪z, L⟫ + ⟪z, f⟫) +
      2 * ⟪mid v u - z, v - u⟫ := by
  have hp : ‖v‖ ^ 2 - ‖u‖ ^ 2 = 2 * ⟪mid v u, v - u⟫ := by
    rw [mid, real_inner_smul_left, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm v u]
    ring
  have hz : ⟪z, v - u⟫ = k * (⟪z, L⟫ + ⟪z, f⟫) := by
    rw [hstep, real_inner_smul_right, inner_add_right]
  rw [hp, inner_sub_left, hz]
  ring

/-- From a one-sided spatial bound, forcing and averaging estimates to
the endpoint recurrence with varying weights. The norm is the frozen norm.
No bound on the norm of the principal term L or on the mesh ratio is used. -/
theorem endpointEnergy (u v z L f : V) (k C B d A E₀ E₁ : ℝ)
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hB : 1 ≤ B)
    (hstep : v - u = k • (L + f))
    (hspatial : ⟪z, L⟫ ≤ C * d ^ 2)
    (hz : ‖z‖ ≤ d) (hincr : ‖v - u‖ ≤ d)
    (hforcing : ‖f‖ ≤ C * (d + A))
    (havg : ‖mid v u - z‖ ≤ C * k * (d + A))
    (hweight : E₁ - E₀ ≤ ‖v‖ ^ 2 - ‖u‖ ^ 2 + C * k * d ^ 2)
    (hgraph : d ^ 2 ≤ B * (E₁ + E₀)) :
    E₁ - E₀ ≤ 9 * C * B * k * (E₁ + E₀ + A ^ 2) := by
  have hd := (norm_nonneg z).trans hz
  have hsource : ⟪z, f⟫ ≤ d * (C * (d + A)) :=
    (real_inner_le_norm z f).trans (mul_le_mul hz hforcing (norm_nonneg _) hd)
  have hmix : ⟪mid v u - z, v - u⟫ ≤ C * k * (d + A) * d :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul havg hincr (norm_nonneg _) ((norm_nonneg _).trans havg))
  rw [polarizedStep u v z L f k hstep] at hweight
  have hpair := mul_le_mul_of_nonneg_left (add_le_add hspatial hsource)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk)
  have hck := mul_nonneg hC hk
  have hyoung := mul_nonneg hck (sq_nonneg (d - A))
  have hcomp := mul_le_mul_of_nonneg_left hgraph hck
  have hscale := mul_nonneg hck (mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg A))
  have hn := mul_nonneg hck (sq_nonneg A)
  linarith only [hweight, hpair, hmix, hyoung, hcomp, hscale, hn]

/-- A one-sided test suffices to exclude a nonzero homogeneous midpoint
solution, even if the spatial operator has a large skew part. -/
theorem homogeneousStep (z L f : V) (s C : ℝ) (hs : 0 ≤ s) (hsmall : s * C < 1)
    (hstep : z = (s / 2) • (L + f))
    (hspatial : ⟪z, L⟫ ≤ C * ‖z‖ ^ 2)
    (hforcing : ‖f‖ ≤ C * ‖z‖) : z = 0 := by
  have he := congrArg (fun w : V => ⟪z, w⟫) hstep
  simp only [real_inner_self_eq_norm_sq, real_inner_smul_right, inner_add_right] at he
  have hf := (real_inner_le_norm z f).trans
    (mul_le_mul_of_nonneg_left hforcing (norm_nonneg z))
  have hb := mul_le_mul_of_nonneg_left (add_le_add hspatial hf) hs
  by_contra hn
  have ht := mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos (norm_pos_iff.mpr hn))
  linarith only [ht, he, hb]

/-- Apply the homogeneous estimate to two compatible midpoint values.
The hypotheses are only needed on the two roots under comparison. -/
theorem uniqueCompatible {Y : Type*} (P : Y → V) (x y : Y) (L f : V)
    (s C : ℝ) (hs : 0 ≤ s) (hsmall : s * C < 1)
    (hrecover : Function.Injective P)
    (hstep : P x - P y = (s / 2) • (L + f))
    (hspatial : ⟪P x - P y, L⟫ ≤ C * ‖P x - P y‖ ^ 2)
    (hforcing : ‖f‖ ≤ C * ‖P x - P y‖) : x = y := by
  exact hrecover (sub_eq_zero.mp (homogeneousStep _ L f s C hs hsmall hstep hspatial hforcing))

/-- The endpoint Jacobian I − (s/2)D is bijective from the tested
linearized estimate on its kernel. P is the linearized recovery embedding,
L the linearized compatible rate, and r the chain-rule correction. -/
theorem jacobianBijective {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (D : X →ₗ[ℝ] X) (P : X →ₗ[ℝ] V) (L r : X → V)
    (s C : ℝ) (hs : 0 ≤ s) (hsmall : s * C < 1)
    (hrecover : Function.Injective P)
    (hchain : ∀ v, P (D v) = L v + r v)
    (hspatial : ∀ v, v = (s / 2) • D v → ⟪P v, L v⟫ ≤ C * ‖P v‖ ^ 2)
    (hforcing : ∀ v, v = (s / 2) • D v → ‖r v‖ ≤ C * ‖P v‖) :
    Function.Bijective ⇑(LinearMap.id - (s / 2) • D : X →ₗ[ℝ] X) := by
  have hinj : Function.Injective ⇑(LinearMap.id - (s / 2) • D : X →ₗ[ℝ] X) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, sub_eq_zero] at hv
    have hz := congrArg P hv
    rw [map_smul, hchain] at hz
    apply hrecover
    rw [map_zero]
    exact homogeneousStep (P v) (L v) (r v) s C hs hsmall hz (hspatial v hv) (hforcing v hv)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end Energy

end Repair.Midpoint

#print axioms Repair.Midpoint.backwardDiv
#print axioms Repair.Midpoint.gaussDirectionalDerivative
#print axioms Repair.Midpoint.gaussSecant
#print axioms Repair.Midpoint.gaussAtMidpoint
#print axioms Repair.Midpoint.gaussResidual
#print axioms Repair.Midpoint.gaussConserved
#print axioms Repair.Midpoint.gaussTwoRoots
#print axioms Repair.Midpoint.gaussKernelVariation
#print axioms Repair.Midpoint.ProductStep.averageExpansion
#print axioms Repair.Midpoint.ProductStep.secantExpansion
#print axioms Repair.Midpoint.ProductStep.defectBounds
#print axioms Repair.Midpoint.polarizedStep
#print axioms Repair.Midpoint.endpointEnergy
#print axioms Repair.Midpoint.homogeneousStep
#print axioms Repair.Midpoint.uniqueCompatible
#print axioms Repair.Midpoint.jacobianBijective
