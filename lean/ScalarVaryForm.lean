import ScalarStressSpace

/-! Local metric variation of a density consisting of a momentum
quadratic divided by volume and a gradient quadratic times volume. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}


namespace KG

theorem density_derivative {v g : ℝ → ℝ} {a b : ℝ} (p : ℝ) (h0 : v 0 ≠ 0)
    (hv : HasDerivAt v (v 0 / 2 * a) 0) (hg : HasDerivAt g (-b) 0) :
    HasDerivAt (fun r : ℝ => v r * (p / (2 * v r ^ 2) + g r / 2))
      (-v 0 / 2 * (b - a * ((g 0 - p / v 0 ^ 2) / 2))) 0 := by
  have P := (hasDerivAt_const (0:ℝ) p).fun_div ((hv.pow 2).const_mul 2)
    (show (2:ℝ) * v 0 ^ 2 ≠ 0 by positivity)
  apply (hv.fun_mul (P.fun_add (hg.div_const 2))).congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

def gradPair (e : ℝ) (f : Fields) (z : SpaceTime) (i j : Axis) :=
  dot (normalGradient e f z i) (normalGradient e f z j)

def term (e μ : ℝ) (f : Fields) (z : SpaceTime) (X : V) :=
  (∑ i, ∑ j, inv X i j * gradPair e f z i j) + μ^2*dot (f.φ z) (f.φ z)

theorem term_derivative (e μ : ℝ) (f : Fields) (z : SpaceTime)
    {W : V} {S : Mat} (h : ∀ i j, HasDerivAt (fun r : ℝ => inv (f.X z + r • W) i j)
      (-S i j) 0) :
    HasDerivAt (fun r : ℝ => term e μ f z (f.X z + r • W))
      (-(∑ i, ∑ j, gradPair e f z i j * S i j)) 0 := by
  have D := HasDerivAt.fun_sum (u:=univ) fun i _ =>
    HasDerivAt.fun_sum (u:=univ) fun j _ =>
      (h i j).mul_const (gradPair e f z i j)
  apply (D.add_const (μ^2 * dot (f.φ z) (f.φ z))).congr_deriv
  simp only [neg_mul,sum_neg_distrib,mul_comm (S _ _) (gradPair _ _ _ _ _)]

theorem contraction (e μ : ℝ) (f : Fields) (z : SpaceTime) (S : Mat) :
    (∑ i, ∑ j, kgSpatial e μ f i j z * S i j) =
    (∑ i, ∑ j, gradPair e f z i j * S i j) -
    (∑ i, ∑ j, q (f.X z) i j * S i j) * kgTrace e μ f z := by
  simp only [kgSpatial,gradPair,sub_mul,sum_sub_distrib,sum_mul,mul_assoc,
    mul_comm (kgTrace e μ f z) (S _ _)]

end KG

theorem kg_vary_of {z : SpaceTime} {W : SpaceTime → V} {S : Mat}
    (hd : 0 < (q (f.X z)).det)
    (hv : HasDerivAt (fun r : ℝ => vol (f.X z + r • W z))
      (vol (f.X z) / 2 * ∑ i, ∑ j, q (f.X z) i j * S i j) 0)
    (hi : ∀ i j, HasDerivAt (fun r : ℝ => inv (f.X z + r • W z) i j) (-S i j) 0)
    (e μ : ℝ) :
    HasDerivAt (fun r : ℝ => vol (f.X z + r • W z) * kgEnergy e μ (metricVariation f W r) z)
      (-vol (f.X z) / 2 * ∑ i, ∑ j, kgSpatial e μ f i j z * S i j) 0 := by
  let v (r : ℝ) := vol (f.X z + r • W z)
  have V0 : v 0 = vol (f.X z) := by simp [v]
  have V : HasDerivAt v (v 0 / 2 * ∑ i, ∑ j, q (f.X z) i j * S i j) 0 := by
    rw [V0]
    exact hv
  have P : v 0 ≠ 0 := V0.symm ▸ (Real.sqrt_pos.mpr hd).ne'
  have D := KG.density_derivative (dot (f.p z) (f.p z)) P V
    (KG.term_derivative e μ f z hi)
  rw [KG.contraction]
  simp only [V0,zero_smul,add_zero] at D
  exact D

#print axioms kg_vary_of
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
