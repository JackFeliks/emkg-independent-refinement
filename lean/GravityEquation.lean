import MatterKinematics
import GravitySymbol

noncomputable section
namespace EMKG.Full.GravityEquation
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open MatterSymbol (regular smooth_density jet_regular axis flux_direction)
open GravitySymbol (Input)
open Repair.JetVariation (velocity fluxD)
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-! Exact restriction of the nonlinear continuum Hamiltonian to variations
of the gravitational momenta and first spatial derivatives. The metric,
lapse and shift vary in the outer differential of the mixed terms. -/

def project (j : OJet) : Input := (j.1.2.1,j.1.2.2.1)
def embed (x : Input) : OJet := ((0,x.1,x.2,0),0)
def onlyX (u : V) : OJet := ((u,0),0)
def extend (x : Input) : Fibre := (x.1,x.2,0)

private theorem line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a

private theorem density_line (κ e μ : ℝ) (j : OJet) (hj : regular j) (v : Input) (s : ℝ) :
    continuumDensity κ e μ (j + s • embed v) = continuumDensity κ e μ j +
      s * fibreHessian κ j.1.1 (extend (project j)) (extend v) +
      s^2 * fibreDensity κ j.1.1 (extend v) := by
  let X := j.1.1
  let a := extend (project j)
  let b := extend v
  have he : continuumDensity κ e μ (j+s • embed v) =
      continuumDensity κ e μ j + (fibreDensity κ X (a+s • b) - fibreDensity κ X a) := by
    have hr : repair κ X 0 = 0 := by simp [repair,L,q,N,shift]
    simp only [continuumDensity,a,b,project,extend,embed,fibreDensity,gravity,Prod.fst_add,
      Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,hr]
    unfold X
    abel
  rw [he]
  have h := hessian_polarization κ X hj.1 hj.2 a (s • b)
  rw [map_smul,smul_eq_mul,fibre_scale] at h
  change _ = _ + s * fibreHessian κ X a b + s^2 * fibreDensity κ X b
  rw [h]
  ring

theorem gradient_fast (κ e μ : ℝ) (j : OJet) (hj : regular j) (v : Input) :
    grad (continuumDensity κ e μ) j (embed v) =
      fibreHessian κ j.1.1 (extend (project j)) (extend v) := by
  let c := continuumDensity κ e μ j
  let d := fibreHessian κ j.1.1 (extend (project j)) (extend v)
  let a := fibreDensity κ j.1.1 (extend v)
  have he : (fun s : ℝ => continuumDensity κ e μ (j+s • embed v)) =
      (fun s : ℝ => c+s*d+s^2*a) := funext (density_line κ e μ j hj v)
  have h := ((smooth_density κ e μ j hj).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line j (embed v)) (by simp)
  simp only [Function.comp_def] at h
  rw [he] at h
  apply h.unique
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const d).const_add c).fun_add
    (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const a)

theorem hessian_fixed (κ e μ : ℝ) (j u : OJet) (hj : regular j) (hu : u.1.1 = 0)
    (v : Input) :
    hess (continuumDensity κ e μ) j u (embed v) =
      fibreHessian κ j.1.1 (extend (project u)) (extend v) := by
  let H := fibreHessian κ j.1.1
  have eq : (fun s : ℝ => grad (continuumDensity κ e μ) (j+s • u) (embed v)) =
      (fun s : ℝ => H (extend (project j)) (extend v) + s * H (extend (project u)) (extend v)) := by
    funext s
    have hx : (j+s • u).1.1 = j.1.1 := by simp [hu]
    have hr : regular (j+s • u) := by unfold regular; rw [hx]; exact hj
    have h : extend (project (j+s • u)) = extend (project j)+s • extend (project u) := by
      simp only [extend,project,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]
    rw [gradient_fast κ e μ _ hr,hx,h,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  have hs : ContDiffAt ℝ 2 (continuumDensity κ e μ) j := (smooth_density κ e μ j hj).of_le
    (WithTop.coe_le_coe.mpr (le_top (a := (2 : ENat))))
  have hg : ContDiffAt ℝ 1 (grad (continuumDensity κ e μ)) j := hs.fderiv_right (by norm_num)
  have d := ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line j u) (by simp)).clm_apply (hasDerivAt_const (0:ℝ) (embed v))
  simp only [Function.comp_apply,map_zero,add_zero] at d
  rw [eq] at d
  exact d.unique (by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const
    (H (extend (project u)) (extend v))).const_add (H (extend (project j)) (extend v)))

theorem hessian_split (κ e μ : ℝ) (j u : OJet) (hj : regular j) (v : Input) :
    hess (continuumDensity κ e μ) j u (embed v) =
      hess (continuumDensity κ e μ) j (onlyX u.1.1) (embed v) +
      fibreHessian κ j.1.1 (extend (project u)) (extend v) := by
  have h := hessian_fixed κ e μ j (u-onlyX u.1.1) hj (by simp [onlyX]) v
  rw [map_sub,sub_apply,show project (u-onlyX u.1.1) = project u by simp [project,onlyX]] at h
  exact (sub_eq_iff_eq_add'.mp h)

#print axioms gradient_fast
#print axioms hessian_fixed
#print axioms hessian_split
end EMKG.Full.GravityEquation
