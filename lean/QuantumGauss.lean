import QuantumGrid

/-! Smeared gauge transformations. The Hamiltonian generator of the
classical Gauss sum is the actual link and charged scalar gauge generator. -/
noncomputable section
namespace EMKG.Full.PreQ
open scoped ContDiff
open Complex Filter Topology
open Repair.Midpoint.Gauge (Shifts ForwardCommutes)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
variable {ι : Type} [Fintype ι] {T : Shifts ι} {h κ e μ : ℝ} {y : Phase ι} {ψ : Phase ι → ℂ}


open Repair.Midpoint.Gauge (generator gaugePairing rate)

def gaussSum (T : Shifts ι) (h e : ℝ) (χ : ι → ℝ) (y : Phase ι) : ℝ :=
  ∑ x, χ x * gaussSite T h e x y

theorem gaussSum_smooth {n : WithTop ENat} (χ : ι → ℝ) :
    ContDiffAt ℝ n (gaussSum T h e χ) y :=
  ContDiffAt.sum fun x _ => contDiffAt_const.mul (gauss_smooth T h e x)

theorem gaussSum_d (χ : ι → ℝ) (y v : Phase ι) :
    fderiv ℝ (gaussSum T h e χ) y v = ∑ x, χ x * rate T h e y.2 v.2 x := by
  let u := fun s : ℝ => y + s • v
  have hu : HasDerivAt u v 0 := by
    simpa [u] using! (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y)
  have D (x : ι) : HasDerivAt (fun s => gaussSite T h e x (u s)) (rate T h e y.2 v.2 x) 0 := by
    have d := Repair.Midpoint.Gauge.densityDerivative T h e x (fun s => (u s).2) 0 v.2 hu.snd
    rw [show u 0 = y by simp [u]] at d
    exact d
  refine (differential_line ((gaussSum_smooth (n:=1) χ).differentiableAt one_ne_zero) v).unique ?_
  exact HasDerivAt.fun_sum fun x _ => (D x).const_mul (χ x)

theorem gaussSum_field (T : Shifts ι) (h e : ℝ) (χ : ι → ℝ) (y : Phase ι) :
    field raiseOmega (gaussSum T h e χ) y = (0,generator T h e y.2 χ) := by
  symm
  apply raise_unique
  intro v
  rw [skew,gaussSum_d]
  simp [omega,gaugePairing]

theorem gaussSum_poisson (T : Shifts ι) (h e : ℝ) (χ η : ι → ℝ) (y : Phase ι) :
    poisson raiseOmega (gaussSum T h e χ) (gaussSum T h e η) y = 0 := by
  rw [poisson,gaussSum_field,gaussSum_d]
  apply Finset.sum_eq_zero
  intro x _
  apply mul_eq_zero_of_right
  simp [rate,generator,Repair.Midpoint.Gauge.spin,Repair.Midpoint.Gauge.project,
    Repair.Midpoint.gaussRate,Repair.Midpoint.charge]
  apply Or.inr
  ring

theorem gaussSum_H (hc : ForwardCommutes T) (hh : h ≠ 0)
    (hF : DifferentiableAt ℝ (H T h κ e μ) y) (χ : ι → ℝ) :
    poisson raiseOmega (gaussSum T h e χ) (H T h κ e μ) y = 0 := by
  rw [poisson,gaussSum_d]
  exact Finset.sum_eq_zero fun x _ => by rw [gauss hc hh (canonical_grid hF) x,mul_zero]

theorem gauge_abelian (T : Shifts ι) (h e ℏ : ℝ) (χ η : ι → ℝ)
    (hψ : ContDiffAt ℝ 2 ψ y) :
    comm (op raiseOmega ℏ (gaussSum T h e χ)) (op raiseOmega ℏ (gaussSum T h e η)) ψ y = 0 :=
  poisson_zero_comm skew_grid ℏ (gaussSum_smooth χ) (gaussSum_smooth η) hψ
    (Eventually.of_forall (gaussSum_poisson T h e χ η))

theorem gauge_comm (hc : ForwardCommutes T) (hh : h ≠ 0) (he : e ≠ 0) (κ μ ℏ : ℝ)
    (hy : ∀ i, Domain (Relative.slots (base h) (J T h) y i))
    (hψ : ContDiffAt ℝ 2 ψ y) (χ : ι → ℝ) :
    comm (op raiseOmega ℏ (gaussSum T h e χ)) (op raiseOmega ℏ (H T h κ e μ)) ψ y = 0 := by
  have hF := grid_smooth (n:=2) hh he κ μ hy
  refine poisson_zero_comm skew_grid ℏ (gaussSum_smooth χ) hF hψ ?_
  filter_upwards [hF.eventually (by norm_num)] with z hz
  exact gaussSum_H hc hh (hz.differentiableAt (by norm_num)) χ

#print axioms gaussSum_field
#print axioms gauge_abelian
#print axioms gauge_comm
end EMKG.Full.PreQ
