import MagneticMetric
import RateBounds

/-! Initial spatial curvature is stationary to first order for the magnetic
family. The mixed metric velocity contributes to the connection, but drops
out of every linearized spatial Ricci component. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Physical ADM ADM.RicciCalc SmoothLimit
open scoped ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576

private theorem connection_diff {k : SpaceTime → Mat}
    (hk : ∀ i j, ContDiff ℝ ∞ (fun z => k z i j)) (a i j b : Axis) (z : SpaceTime) :
    dx (firstConnection k a i j) b z =
      dx (dx (entry k j a) i) b z + dx (dx (entry k i a) j) b z -
      dx (dx (entry k i j) a) b z := by
  have K (r s t : Axis) : ContDiff ℝ ∞ (dx (entry k r s) t) := smooth_dx (hk r s) t
  unfold firstConnection
  rw [derivative_sub ((K j a i).add (K i a j)) (K i j a),derivative_add (K j a i) (K i a j)]

private theorem form_smooth (d : MagneticData) (i j : Axis) :
    ContDiff ℝ ∞ (fun z => d.secondForm 1 2 1 z i j) := by
  have B : ContDiff ℝ ∞ (fun z : SpaceTime => z.2 0) := by fun_prop
  fin_cases i <;> fin_cases j
  · exact (d.smooth_longitudinal 1 2 1).comp B
  · exact (d.smooth_offDiag 1).comp B
  · exact contDiff_const
  · exact (d.smooth_offDiag 1).comp B
  all_goals exact contDiff_const

theorem magnetic_linear_ricci (d : MagneticData) (i j : Axis) (z : SpaceTime) :
    firstRicci (d.secondForm 1 2 1) i j z = 0 := by
  simp only [firstRicci,connection_diff (form_smooth d),Fin.sum_univ_three]
  unfold entry
  fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [MagneticData.secondForm,MagneticData.shapeMatrix,
      axis_second (d.smooth_longitudinal 1 2 1),axis_second (d.smooth_offDiag 1),constant_second]

variable {T : ℝ} {f : Fields}

theorem magnetic_ricci_variation (d : MagneticData) (S : Spacetime 1 2 1 T (d.fields 1 2 1) f)
    (i j : Axis) : Variation (spatialRicci (spatialLeviCivita f.X) i j) 0 :=
  (ricci_variation S.regular (initial_flat d S.eq) (form_smooth d)
    (q_component_velocity d S.pos.le S.regular S.periodic S.eq S.law) i j).change_rate
      (magnetic_linear_ricci d i j)

theorem magnetic_ricci_initial (S : Spacetime 1 2 1 T magneticData f)
    (x : Spatial) (i j : Axis) :
    spatialRicci (spatialLeviCivita f.X) i j (0,x) = 0 ∧
    HasDerivAt (fun t => spatialRicci (spatialLeviCivita f.X) i j (t,x)) 0 0 := by
  have r := magnetic_ricci_variation magneticExample S i j
  exact ⟨r.zero x,(scalar_rate r.smooth x).congr_deriv (r.rate x)⟩

theorem magnetic_ricci_bound (S : Spacetime 1 2 1 T magneticData f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ cube, ∀ i j : Axis,
      |spatialRicci (spatialLeviCivita f.X) i j (t,x)| ≤ C*t^2 := by
  have h (i j : Axis) := magnetic_ricci_variation magneticExample S i j
  have flat (i j : Axis) : Flat 2 (spatialRicci (spatialLeviCivita f.X) i j) := by
    intro k hk x
    interval_cases k
    · exact (h i j).zero x
    · exact (h i j).rate x
  choose C hC B using fun i j => scalar_flat_bound (h i j).smooth T (flat i j)
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => hC i j)),?_⟩
  intro t ht x hx i j
  refine (B i j t ht x hx).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg t))
  exact (Finset.single_le_sum (f:=C i) (fun k _ => hC i k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun a => ∑ b, C a b)
      (fun a _ => Finset.sum_nonneg (fun b _ => hC a b)) (Finset.mem_univ i))

#print axioms magnetic_linear_ricci
#print axioms magnetic_ricci_variation
#print axioms magnetic_ricci_initial
#print axioms magnetic_ricci_bound
end EMKG.Full.Geometry.Charged.Jets.Cauchy
