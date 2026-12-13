import RateStress
import RateForceKinetic
/-! Unweighted by the lapse. Freeze the spatial metric as one independent
variable and leave all physical fields, including gauge curvature, live. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy


def energyAt (X : V) (f : Fields) (z : SpaceTime) :=
  let φ := f.φ z
  let p := f.p z
  let E := fun i => f.E i z
  let B := fun i j => spatialD (f.A j) z i - spatialD (f.A i) z j
  let w := fun i => chargedD 2 (f.A i z) φ (spatialD f.φ z i)
  ((∑ i, ∑ k, q X i k * E i * E k) + dot p p) / (2 * vol X) +
    vol X / 4 * (∑ i, ∑ j, ∑ k, ∑ l, inv X i k * inv X j l * B i j * B k l) +
    vol X / 2 * ((∑ i, ∑ j, inv X i j * dot (w i) (w j)) + (1:ℝ)^2 * dot φ φ)

theorem at_density (hf : RegularFields f) (z : SpaceTime) :
    H 1 2 1 f z = kinN 1 (f.X z) (f.P z) + energyAt (f.X z) f z -
      vol (f.X z)*spatialScalar f.X z := by
  have v : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  rw [← normal_density 1 2 1 one_ne_zero hf z]
  simp only [normalMatterEnergy,energyAt]
  field_simp
  ring

theorem at_trace {b : Fields} (hf : RegularFields f) (hb : RegularFields b)
    (eq : SliceEq f b) (x : Spatial) (X : V) :
    energyAt X f (0,x) = energyAt X b (0,x) := by
  have F (y : Spatial) : f.φ (0,y) = b.φ (0,y) := congrArg (fun u => u.2.1.2) (eq y)
  have A (i) (y : Spatial) : f.A i (0,y) = b.A i (0,y) := congrArg (fun u => u.2.1.1 i) (eq y)
  have E (i) : f.E i (0,x) = b.E i (0,x) := congrArg (fun u => u.2.2.1 i) (eq x)
  have P : f.p (0,x) = b.p (0,x) := congrArg (fun u => u.2.2.2) (eq x)
  have B (i) := spatial_trace (hf.A i) (hb.A i) (A i) x
  simp only [energyAt,F,A,E,P,B,spatial_trace hf.φ hb.φ F x]

def mixedEnergy (f : Fields) (x : Spatial) (y : V × ℝ) :=
  kinN 1 y.1 (f.P (y.2,x)) + energyAt y.1 f (y.2,x)

theorem mixedEnergy_diff (hf : RegularFields f) (x : Spatial) :
    DifferentiableAt ℝ (mixedEnergy f x) (f.X (0,x),0) := by
  let p : V × ℝ := (f.X (0,x),0)
  let r : V × ℝ → SpaceTime := fun y => (y.2,x)
  have C : ContDiff ℝ ∞ r := contDiff_snd.prodMk contDiff_const
  have X : ContDiffAt ℝ ∞ (fun y : V × ℝ => y.1) p := contDiffAt_fst
  have Q := cd_q X
  have I := cd_inv X (hf.det (0,x))
  have U := cd_vol X (hf.det (0,x))
  have nz : 0 < vol p.1 := Real.sqrt_pos.mpr (hf.det _)
  have P := cd_q ((hf.P.comp C).contDiffAt (x := p))
  have A (i) := (hf.A i).comp C
  have E (i) := (hf.E i).comp C
  have F := hf.φ.comp C
  have W := hf.p.comp C
  have B (i j) := (smooth_dx (hf.A i) j).comp C
  have D (i) := (smooth_dx hf.φ i).comp C
  have S : ContDiffAt ℝ ∞ (mixedEnergy f x) p := by
    have M (i j) : ContDiffAt ℝ ∞ (fun y : V × ℝ => mix y.1 (f.P (r y)) i j) p :=
      ContDiffAt.sum fun k _ => (Q i k).mul (P k j)
    have G (i) : ContDiffAt ℝ ∞ (fun y : V × ℝ =>
        chargedD 2 (f.A i (r y)) (f.φ (r y)) (spatialD f.φ (r y) i)) p := by
      have L := (A i).contDiffAt (x:=p)
      have V₁ := F.contDiffAt (x:=p)
      have J := (D i).contDiffAt (x:=p)
      exact (J.fst.sub ((contDiffAt_const.mul L).mul V₁.snd)).prodMk
        (J.snd.add ((contDiffAt_const.mul L).mul V₁.fst))
    have Z (i j) := (((B j i).sub (B i j)).contDiffAt (x:=p))
    have Y (i) := (E i).contDiffAt (x:=p)
    have pair {a b : V × ℝ → Plane} (sa : ContDiffAt ℝ ∞ a p)
        (sb : ContDiffAt ℝ ∞ b p) : ContDiffAt ℝ ∞ (fun y => dot (a y) (b y)) p :=
      (sa.fst.mul sb.fst).add (sa.snd.mul sb.snd)
    unfold mixedEnergy kinN tr energyAt
    dsimp only
    refine ContDiffAt.add ((contDiffAt_const.div U nz.ne').mul
      ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (M i j).mul (M j i)).sub
        (((ContDiffAt.sum fun i _ => M i i).pow 2).div_const 2))) ?_
    refine ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_
    · exact ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ((Q i j).mul (Y i)).mul (Y j)).add (pair W.contDiffAt W.contDiffAt)).div
          (contDiffAt_const.mul U) (mul_ne_zero (by norm_num) nz.ne')
    · exact (U.div_const 4).mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
          (((I i k).mul (I j l)).mul (Z i j)).mul (Z k l))
    · exact (U.div_const 2).mul ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (I i j).mul (pair (G i) (G j))).add (contDiffAt_const.mul
          (pair F.contDiffAt F.contDiffAt)))
  exact S.differentiableAt (by simp)

theorem combine_rates {U : V × ℝ → ℝ} {a : ℝ → V} {v : V} {m n : ℝ}
    (hu : DifferentiableAt ℝ U (a 0,0)) (ha : HasDerivAt a v 0)
    (hm : HasDerivAt (fun t : ℝ => U (a 0+t • v,0)) m 0)
    (hn : HasDerivAt (fun t : ℝ => U (a 0,t)) n 0) :
    HasDerivAt (fun t : ℝ => U (a t,t)) (m+n) 0 := by
  have L : HasDerivAt (fun t : ℝ => a 0+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (a 0))
  have D (g : ℝ → V × ℝ) {v₁ : V × ℝ} (eq : g 0 = (a 0,0)) (dg : HasDerivAt g v₁ 0) :
      HasDerivAt (fun t => U (g t)) (fderiv ℝ U (a 0,0) v₁) 0 := by
    have d : HasFDerivAt U (fderiv ℝ U (a 0,0)) (g 0) := by rw [eq]; exact hu.hasFDerivAt
    exact d.comp_hasDerivAt 0 dg
  have C := D _ (by simp) (L.prodMk (hasDerivAt_const _ (0:ℝ)))
  have H := D _ rfl ((hasDerivAt_const _ (a 0)).prodMk (hasDerivAt_id' 0))
  rw [hm.unique C,hn.unique H,← map_add]
  simpa only [Prod.mk_add_mk,add_zero,zero_add] using
    D (fun t => (a t,t)) rfl (ha.prodMk (hasDerivAt_id' 0))

#print axioms mixedEnergy_diff

end ADM

end EMKG.Full.Geometry.Charged.Jets
