import RegExampleData

/-! A second nonsymmetric matter datum. The three transverse electric
components depend on three different coordinates. Both the electric
intensity and the scalar momentum magnitude vary while their contributions
to the constraint sum to the fixed value of the center slice. -/

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real Matrix
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open Algebra Subsidiary Gowdy ExactTest
open Repair.Midpoint Repair.Midpoint.Gauge

def transverse (x : Spatial) (j : Fin 3) : ℝ := (1 + Real.cos (x (j+1))) / 4

def intensity (x : Spatial) : ℝ := ∑ j, (transverse x j)^2

def transverseData (x : Spatial) : CanonicalPoint :=
  ((centerData x).1,(0,(0,0)),(transverse x,(Real.sqrt (1-intensity x),0)))

theorem transverse_other (j : Fin 3) : j + 1 ≠ j := by
  fin_cases j <;> decide

theorem intensity_bound (x : Spatial) : intensity x ≤ 3/4 := by
  have cap (j : Fin 3) : (transverse x j)^2 ≤ (1/2:ℝ)^2 := by
    apply pow_le_pow_left₀
    · exact div_nonneg (by linarith [Real.neg_one_le_cos (x (j+1))]) (by norm_num)
    · unfold transverse
      linarith [Real.cos_le_one (x (j+1))]
  exact (Finset.sum_le_sum (s := Finset.univ) fun j _ => cap j).trans_eq (by norm_num)

theorem electric_smooth : ContDiff ℝ ∞ transverseData := by
  have H (j : Fin 3) : ContDiff ℝ ∞ (fun x => transverse x j) :=
    (contDiff_const.add (contDiff_apply ℝ ℝ (j+1)).cos).div_const _
  have B : ContDiff ℝ ∞ intensity := by
    unfold intensity
    apply ContDiff.sum
    exact fun j _ => (H j).pow 2
  have P : ContDiff ℝ ∞ (fun x => Real.sqrt (1-intensity x)) :=
    (contDiff_const.sub B).sqrt (fun x => by
      change 1 - intensity x ≠ 0
      linarith [intensity_bound x])
  exact contDiff_const.prodMk
    (contDiff_const.prodMk ((contDiff_pi.mpr H).prodMk (P.prodMk contDiff_const)))

theorem electric_periodic : FieldPeriodic (fun z => transverseData z.2) := by
  intro t x y h
  have eq : transverse x = transverse y := by
    funext j
    obtain ⟨k,hk⟩ := h (j+1)
    rw [transverse,transverse,hk,Real.cos_add_int_mul_two_pi]
  simp only [transverseData,centerData,intensity,eq]

theorem electric_energy (z : SpaceTime) :
    normalMatterEnergy 1 (1/2) (initial transverseData) z = 1/2 := by
  have vol1 : vol ((initial transverseData).X z) = 1 := by
    change vol (centerData z.2).1.1 = 1
    rw [center_config,vol,Length.flat_q,Matrix.det_one,Real.sqrt_one]
  have q1 : q ((initial transverseData).X z) = 1 := by
    change q (centerData z.2).1.1 = 1
    rw [center_config,Length.flat_q]
  have hs : Real.sqrt (1-intensity z.2) * Real.sqrt (1-intensity z.2) = 1-intensity z.2 :=
    Real.mul_self_sqrt (by linarith [intensity_bound z.2])
  simp only [normalMatterEnergy,vol1,q1]
  simp [initial,transverseData,spatialD,chargedD,dot,Matrix.one_apply,hs]
  simp [intensity,sq]

theorem transverse_rate (z : SpaceTime) (j : Fin 3) :
    spatialD ((initial transverseData).E j) z j = 0 := by
  let L : SpaceTime →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (j+1)).comp (ContinuousLinearMap.snd ℝ ℝ Spatial)
  let g : ℝ → ℝ := fun x => (1 + Real.cos x) / 4
  have hg : ContDiff ℝ ∞ g := (contDiff_const.add contDiff_id.cos).div_const _
  have h := (hg.differentiable (by simp) (L z)).hasDerivAt
  change (fderiv ℝ (g ∘ L) z) (direction j) = _
  rw [(h.hasFDerivAt.comp z L.hasFDerivAt).fderiv]
  simp [L,direction]

theorem electric_constraints : Constrained 3 1 (1/2) transverseData := by
  intro x
  obtain ⟨⟨ham,mom⟩,pri,_⟩ := center_constraints x
  refine ⟨⟨?_,?_⟩,pri,?_⟩
  · unfold hamC scalarConstraint at ham ⊢
    rw [electric_energy]
    rw [center_energy] at ham
    exact ham
  · intro j
    have H := mom j
    have c : matterMomentum 1 (initial centerData) j (0,x) = 0 := by
      simp [matterMomentum,initial,centerData,node,spatialD,chargedD,dot]
    have r : matterMomentum 1 (initial transverseData) j (0,x) = 0 := by
      simp [matterMomentum,initial,transverseData,spatialD,chargedD,dot]
    unfold momC at H ⊢
    rw [c] at H
    rw [r]
    exact H
  · simp only [continuumGauss,transverse_rate]
    simp [initial,transverseData,Repair.Midpoint.charge]

theorem electric_small (s : ℕ) {δ : ℝ} (hd : 0 ≤ δ) : DataSmall s transverseData δ :=
  (config_trace (f := initial transverseData) s δ (d := transverseData) (fun _ => rfl)).mp
    (flat_small s hd center_config)

theorem electric_admissible (x : Spatial) : (transverseData x).1.1 ∈ admissibleConfigs :=
  node_admissible (ExactTest.scale 0) 0 (by norm_num)

#print axioms electric_smooth
#print axioms electric_periodic
#print axioms electric_energy
#print axioms electric_constraints
#print axioms electric_small
end EMKG.Full.Geometry.Charged.Jets.Cauchy
