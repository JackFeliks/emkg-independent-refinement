import FastReduceQuadratic

/-!
For variations fixing the mesh and the metric configuration, the reduced
velocity is affine along the entire line. Every wave, configuration and
position penalty in the local comparison functional is therefore quadratic
or lower, including all off-diagonal speed coefficients. -/
noncomputable section
namespace EMKG.Full.Length
open PositiveStep Relative
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

private def speed (i j : Fin 3) (z : Jet) :=
  Physical.N z.2.1.1 ^ 2 * Physical.inv z.2.1.1 i j

private def waveCost (κ : ℝ) (u v : Jet) : ℝ :=
  ∑ k : Fin 10, ((reducedJet κ u k - reducedJet κ v k) *
    (reducedJet κ u k - reducedJet κ v k) +
    ((∑ i, ∑ j, speed i j u * (u.2.1.2.2.1 i k - v.2.1.2.2.1 i k) *
      (u.2.1.2.2.1 j k - v.2.1.2.2.1 j k)) +
    ∑ i, speed i i u * (u.2.1.2.2.2 i k - v.2.1.2.2.2 i k) *
      (u.2.1.2.2.2 i k - v.2.1.2.2.2 i k)))

private def configCost (u v : Jet) : ℝ :=
  ∑ k, (u.2.1.1 k - v.2.1.1 k) * (u.2.1.1 k - v.2.1.1 k)

private def posCost (u v : Jet) : ℝ :=
  (∑ i, (u.2.2.2.1.1.1 i - v.2.2.2.1.1.1 i) *
    (u.2.2.2.1.1.1 i - v.2.2.2.1.1.1 i)) +
    ((u.2.2.1.1.1 - v.2.2.1.1.1) * (u.2.2.1.1.1 - v.2.2.1.1.1) +
     (u.2.2.1.1.2 - v.2.2.1.1.2) * (u.2.2.1.1.2 - v.2.2.1.1.2))

private theorem energy_costs (κ e μ K W : ℝ) (u v : Jet) :
    localEnergy κ e μ K W (u,v) =
    rel (mat e μ) u v + K * (waveCost κ u v + configCost u v) + W * posCost u v := rfl

theorem reduced_affine (κ : ℝ) (u w : Jet) (hx : w.2.1.1 = 0) (t : ℝ) :
    reducedJet κ (u+t•w) = reducedJet κ u + t •
      Repair.JetVariation.reduced (Physical.coeff κ) (Physical.wave κ)
        u.2.1.1 w.2.1.2.1 w.2.1.2.2.1 := by
  simp only [reducedJet,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    hx,smul_zero,add_zero,Repair.JetVariation.reduced,Pi.add_apply,Pi.smul_apply,
    map_add,map_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_add]
  abel

private theorem wave_quad (κ : ℝ) (u v w : Jet) (hx : w.2.1.1 = 0) :
    LineQuad (fun t => waveCost κ (u+t•w) v) := by
  simp only [waveCost,speed,reduced_affine κ u w hx,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,hx,smul_zero,add_zero,Pi.add_apply,Pi.smul_apply,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  refine LineQuad.sum fun k => LineQuad.add (LineQuad.dsq _ _ _) (LineQuad.add ?_ ?_)
  · exact LineQuad.sum fun i => LineQuad.sum fun j => LineQuad.dprod _ _ _ _ _ _ _
  · exact LineQuad.sum fun i => LineQuad.dprod _ _ _ _ _ _ _

private theorem config_quad (u v w : Jet) (hx : w.2.1.1 = 0) :
    LineQuad (fun t => configCost (u+t•w) v) := by
  simp only [configCost,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    hx,smul_zero,add_zero]
  exact LineQuad.const _

private theorem pos_quad (u v w : Jet) : LineQuad (fun t => posCost (u+t•w) v) := by
  simp only [posCost,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact LineQuad.add (LineQuad.sum fun i => LineQuad.dsq _ _ _)
    (LineQuad.add (LineQuad.dsq _ _ _) (LineQuad.dsq _ _ _))

private theorem rel_quad (e μ : ℝ) (u v w : Jet) (hw : w.1 = 0) (hx : w.2.1.1 = 0) :
    LineQuad (fun t => rel (mat e μ) (u + t • w) v -
      mat e μ (u + t • (0,0,w.2.2))) := by
  refine ⟨-mat e μ v - grad (mat e μ) v (u-v), -grad (mat e μ) v w, 0, fun t => ?_⟩
  have eq : mat e μ (u+t•w) = mat e μ (u + t • (0,0,w.2.2)) := by
    simp only [mat,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      hw,hx,smul_zero,add_zero]
  simp only [rel,eq,map_sub,map_add,map_smul,smul_eq_mul]
  ring

private theorem fast_quad (κ e μ K W : ℝ) (p : Jet × Jet) (w : Jet)
    (hw : w.1 = 0) (hx : w.2.1.1 = 0) :
    LineQuad (fun t => localEnergy κ e μ K W (p+t•(w,0)) -
      mat e μ (p.1+t•(0,0,w.2.2))) := by
  have line (t : ℝ) : p + t • (w,0) = (p.1+t•w,p.2) := by
    exact Prod.ext rfl (by simp only [Prod.snd_add,Prod.smul_snd,smul_zero,add_zero])
  simp only [line, energy_costs, add_sub_right_comm]
  exact ((rel_quad e μ p.1 p.2 w hw hx).add
    (LineQuad.scale K ((wave_quad κ p.1 p.2 w hx).add (config_quad p.1 p.2 w hx)))).add
      (LineQuad.scale W (pos_quad p.1 p.2 w))

/-- The diagonal cubic action in a fast direction equals its matter part.
Neither smallness of the direction nor a zero mesh is required. -/
theorem fast_reduce (κ e μ K W : ℝ) (p : Jet × Jet) (hp : Domain p.1) (hq : Domain p.2)
    (w : Jet) (hw : w.1 = 0) (hx : w.2.1.1 = 0) :
    thirdForm (localEnergy κ e μ K W) p (w,0) (w,0) (w,0) =
    (fderiv ℝ (fderiv ℝ (fderiv ℝ (mat e μ))) p.1) (0,0,w.2.2) (0,0,w.2.2) (0,0,w.2.2) := by
  refine third_of_quad (localEnergy κ e μ K W) (mat e μ) p (w,0) p.1 (0,0,w.2.2)
    (fun t => localEnergy_smooth κ e μ K W _ ?_ ?_) (fun t => mat_smooth e μ _ ?_)
    (fast_quad κ e μ K W p w hw hx)
  · simpa only [Domain,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,hx,
      smul_zero,add_zero] using hp
  · simpa only [Prod.snd_add,Prod.smul_snd,smul_zero,add_zero] using hq
  · simpa only [Domain,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_zero,smul_zero,add_zero] using hp

#print axioms reduced_affine
#print axioms fast_reduce
end EMKG.Full.Length
