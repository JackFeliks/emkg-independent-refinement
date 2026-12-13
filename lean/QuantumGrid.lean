import QuantumDirac
import Invariants

/-! Exact prequantum commutator for every grid site Gauss function and
the original nonlinear EMKG Hamiltonian. No initial Gauss hypothesis. -/
noncomputable section
namespace EMKG.Full.PreQ
open scoped ContDiff
open Complex Filter Topology
open Repair.Midpoint.Gauge (Shifts ForwardCommutes)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
variable {ι : Type} [Fintype ι] {T : Shifts ι} {h κ e μ : ℝ} {y : Phase ι} {ψ : Phase ι → ℂ}


theorem poisson_zero_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : (E →L[ℝ] ℝ) →L[ℝ] E} {F G : E → ℝ} {u : E → ℂ} {z : E}
    (hJ : SkewMap J) (ℏ : ℝ) (hF : ContDiffAt ℝ 2 F z)
    (hG : ContDiffAt ℝ 2 G z) (hu : ContDiffAt ℝ 2 u z)
    (hz : poisson J F G =ᶠ[𝓝 z] fun _ => 0) :
    comm (op J ℏ F) (op J ℏ G) u z = 0 := by
  rw [dirac hJ ℏ hF hG hu, op, scalar, field, hz.self_of_nhds, hz.fderiv_eq, fderiv_const_apply]
  simp

theorem differential_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {z : E} (hF : DifferentiableAt ℝ F z) (v : E) :
    HasDerivAt (fun s : ℝ => F (z+s • v)) (fderiv ℝ F z v) 0 := by
  have hw : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)
  exact hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw (by simp)

theorem canonical_grid {F : Phase ι → ℝ} (hF : DifferentiableAt ℝ F y) :
    Relative.Canonical F omega y (field raiseOmega F y) := by
  intro v
  rw [omega_field]
  exact differential_line hF v

theorem velocity_grid {F : Phase ι → ℝ} {v : Phase ι} (hF : DifferentiableAt ℝ F y)
    (hc : Relative.Canonical F omega y v) :
    v = field raiseOmega F y :=
  raise_unique _ _ (fun w => (hc w).unique (differential_line hF w))

theorem grid_smooth {n : WithTop ENat} (hh : h ≠ 0) (he : e ≠ 0) (κ μ : ℝ)
    (hy : ∀ i, Domain (Relative.slots (base h) (J T h) y i)) :
    ContDiffAt ℝ n (H T h κ e μ) y := by
  rw [H_eq T h κ e μ hh he]
  unfold Relative.energy
  apply ContDiffAt.sum
  intro i _
  have P : ContDiffAt ℝ n (fun u => Relative.slots (base h) (J T h) u i) y :=
    contDiffAt_const.add (J T h i).contDiff.contDiffAt
  have D := EMKG.Full.smooth_order n κ e μ _ (hy i)
  exact ContDiffAt.comp y (f:=fun u => Relative.slots (base h) (J T h) u i)
    (g:=EMKG.Full.density κ e μ) D P

def gaussSite (T : Shifts ι) (h e : ℝ) (x : ι) (z : Phase ι) : ℝ :=
  Repair.Midpoint.Gauge.density T h e z.2 x

theorem gauss_smooth {n : WithTop ENat} (T : Shifts ι) (h e : ℝ) (x : ι) :
    ContDiffAt ℝ n (gaussSite T h e x) y := by
  let L := (Repair.Midpoint.Gauge.div T h x).toContinuousLinearMap
  change ContDiffAt ℝ n (fun z : Phase ι => L z.2.2.1 +
    e * ((z.2.2.2 x).2 * (z.2.1.2 x).1 - (z.2.2.2 x).1 * (z.2.1.2 x).2)) y
  fun_prop

theorem gauss_poisson (hc : ForwardCommutes T) (hh : h ≠ 0)
    (hF : DifferentiableAt ℝ (H T h κ e μ) y) (x : ι) :
    poisson raiseOmega (gaussSite T h e x) (H T h κ e μ) y = 0 := by
  let v := field raiseOmega (H T h κ e μ) y
  let u := fun s : ℝ => y + s • v
  have hu : HasDerivAt u v 0 := by
    simpa [u] using! (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y)
  have D := Repair.Midpoint.Gauge.densityDerivative T h e x (fun s => (u s).2) 0 v.2 hu.snd
  rw [show u 0 = y by simp [u], gauss hc hh (canonical_grid hF) x] at D
  exact (differential_line ((gauss_smooth (n:=1) T h e x).differentiableAt one_ne_zero) v).unique D

theorem gauss_comm (hc : ForwardCommutes T) (hh : h ≠ 0) (he : e ≠ 0) (κ μ ℏ : ℝ)
    (hy : ∀ i, Domain (Relative.slots (base h) (J T h) y i))
    (hψ : ContDiffAt ℝ 2 ψ y) (x : ι) :
    comm (op raiseOmega ℏ (gaussSite T h e x)) (op raiseOmega ℏ (H T h κ e μ)) ψ y = 0 := by
  have hF := grid_smooth (n:=2) hh he κ μ hy
  refine poisson_zero_comm skew_grid ℏ (gauss_smooth T h e x) hF hψ ?_
  filter_upwards [hF.eventually (by norm_num)] with z hz
  exact gauss_poisson hc hh (hz.differentiableAt (by norm_num)) x

#print axioms gauss_poisson
#print axioms gauss_comm
end EMKG.Full.PreQ
