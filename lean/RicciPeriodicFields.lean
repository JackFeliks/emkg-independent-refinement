import EMKGPropagation
import FieldPeriodicity

/-! Regularity and spatial periodicity of the actual Einstein--matter
residual computed on the spacetime chart. This includes both derivatives
of the metric in its curvature and the derivatives of the matter fields. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1500000

theorem coordD_periodic {f : Field} (hf : ContDiff ℝ ∞ f) (pf : FieldPeriodic f) (i : Index) :
    FieldPeriodic (coordD i f) := by
  rw [scalarD_eq hf]
  exact field_derivative_periodic hf pf _

theorem md_periodic {F : EndField} (hf : smoothEnd F) (pf : FieldPeriodic F) (i : Index) :
    FieldPeriodic (md i F) := by
  intro t x y h
  ext a b
  apply coordD_periodic (hf a b) _ i t x y h
  intro t x y h
  exact congrArg (fun M : Matrix Index Index ℝ => M a b) (pf t x y h)

theorem sliceMetric_periodic (N : ℝ → ℝ) {q : SpaceTime → Matrix Axis Axis ℝ}
    (pq : FieldPeriodic q) : FieldPeriodic (sliceMetric N q) := by
  intro t x y h
  ext a b
  cases a <;> cases b <;> first | rfl | exact congrArg (fun M : Matrix Axis Axis ℝ => M _ _) (pq t x y h)

theorem inverseMetric_periodic {g : EndField} (pg : FieldPeriodic g) :
    FieldPeriodic (inverseMetric g) := fun t x y h => congrArg Inv.inv (pg t x y h)

theorem leviCivita_periodic {g Q : EndField} (hg : smoothEnd g) (pg : FieldPeriodic g)
    (pq : FieldPeriodic Q) (i : Index) : FieldPeriodic (leviCivita g Q i) := by
  have p := md_periodic hg pg
  intro t x y h
  have first : firstChristoffel g i (t,x) = firstChristoffel g i (t,y) := by
    ext a b
    simp only [firstChristoffel,p _ t x y h]
  change Q (t,x) * _ = Q (t,y) * _
  rw [pq t x y h,first]

theorem curvature_periodic {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i))
    (pΓ : ∀ i, FieldPeriodic (Γ i)) (i j : Index) : FieldPeriodic (curvatureForm Γ i j) := by
  intro t x y h
  simp only [curvatureForm,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,md_periodic (hΓ _) (pΓ _) _ t x y h,
    pΓ _ t x y h]

theorem einsteinOf_periodic {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q)
    (pg : FieldPeriodic g) (pQ : FieldPeriodic Q) (a b : Index) : FieldPeriodic (einsteinOf g Q a b) := by
  let Γ := leviCivita g Q
  let U := raisedCurvature Γ Q
  have pΓ (i) : FieldPeriodic (Γ i) := leviCivita_periodic hg pg pQ i
  have pU (i j) : FieldPeriodic (U i j) := fun t x y h =>
    congrArg₂ (·*·) (curvature_periodic (smooth_leviCivita hg hQ) pΓ i j t x y h) (pQ t x y h)
  have pR (i j) : FieldPeriodic (mixedRicci U i j) := by
    intro t x y h
    simp only [mixedRicci,pU _ _ t x y h]
  have pS : FieldPeriodic (scalarRicci U) := by
    intro t x y h
    simp only [scalarRicci,pR _ _ t x y h]
  intro t x y h
  change mixedRicci U a b (t,x) - traceTensor (fun w => scalarRicci U w/2) a b (t,x) =
    mixedRicci U a b (t,y) - traceTensor (fun w => scalarRicci U w/2) a b (t,y)
  rw [pR _ _ t x y h]
  by_cases eq : a=b <;> simp [traceTensor,eq,pS t x y h]

theorem totalStress_periodic {Q : EndField} (pQ : FieldPeriodic Q)
    (e μ : ℝ) {A : OneForm} {u v : Field} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (pA : ∀ i, FieldPeriodic (A i))
    (pu : FieldPeriodic u) (pv : FieldPeriodic v) (a b : Index) : FieldPeriodic (totalStress e μ Q A u v a b) := by
  have pF : FieldPeriodic (faraday A) := by
    intro t x y h
    ext i j
    simp only [faraday,coordD_periodic (hA _) (pA _) _ t x y h]
  have pEM (i j) : FieldPeriodic (emStress Q (faraday A) i j) := by
    intro t x y h
    simp only [emStress,matrixComponents,central,raiseFaraday,Pi.sub_apply,Pi.mul_apply,
      pQ t x y h,pF t x y h]
  have pGrad (s : ℝ) {f k : Field} (hf : ContDiff ℝ ∞ f) (pf : FieldPeriodic f)
      (pk : FieldPeriodic k) (i : Index) : FieldPeriodic (chargedGrad s A f k i) := by
    intro t x y h
    simp only [chargedGrad,coordD_periodic hf pf _ t x y h,pA _ t x y h,pk t x y h]
  have pOne {w : OneForm} (pw : ∀ i, FieldPeriodic (w i)) (i j : Index) :
      FieldPeriodic (oneStress Q w i j) := by
    intro t x y h
    simp only [oneStress_eq,raiseOne,pQ t x y h,pw _ t x y h]
  intro t x y h
  simp only [totalStress,scalarStress,Pi.add_apply,Pi.sub_apply,pEM _ _ t x y h,
    pOne (pGrad e hu pu pv) _ _ t x y h,pOne (pGrad (-e) hv pv pu) _ _ t x y h]
  by_cases eq : a=b <;> simp [traceTensor,eq,massPotential,pu t x y h,pv t x y h]

theorem residualDensity_smooth {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q)
    (hl : ∀ z, (g z).det < 0) {M : Tensor} (hm : ∀ i j, ContDiff ℝ ∞ (M i j)) (a b : Index) :
    ContDiff ℝ ∞ (residualDensity g Q M a b) := by
  have vol : ContDiff ℝ ∞ (lorentzVolume g) :=
    (smooth_determinant hg).neg.sqrt fun z => (neg_pos.mpr (hl z)).ne'
  exact vol.mul (ContDiff.sum fun k _ => ((einsteinOf_smooth hg hQ a k).sub (hm a k)).mul (hQ k b))

theorem residualDensity_periodic {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q)
    (pg : FieldPeriodic g) (pQ : FieldPeriodic Q) {M : Tensor} (pm : ∀ i j, FieldPeriodic (M i j))
    (a b : Index) : FieldPeriodic (residualDensity g Q M a b) := by
  intro t x y h
  simp only [residualDensity,raisedDensity,lorentzVolume,Pi.sub_apply,pg t x y h,pQ t x y h,
    einsteinOf_periodic hg hQ pg pQ _ _ t x y h,pm _ _ t x y h]

theorem emkg_residual_regular_periodic {N : ℝ → ℝ} {q : SpaceTime → Matrix Axis Axis ℝ}
    (hn : ContDiff ℝ ∞ N) (pos : ∀ t, 0 < N t) (hq : smoothEndSpatial q) (perq : FieldPeriodic q)
    (det : ∀ z, 0 < (q z).det) {A : OneForm} {u v : Field} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (pA : ∀ i, FieldPeriodic (A i))
    (pu : FieldPeriodic u) (pv : FieldPeriodic v) (κ e μ : ℝ) :
    let g := sliceMetric N q
    let Q := inverseMetric g
    let D := residualDensity g Q (coupleStress (κ/2) (totalStress e μ Q A u v))
    ∀ a b, ContDiff ℝ ∞ (D a b) ∧ FieldPeriodic (D a b) := by
  intro g Q D a b
  have hg : smoothEnd g := sliceMetric_smooth hn hq
  have pg : FieldPeriodic g := sliceMetric_periodic N perq
  have hl (z) : (g z).det < 0 := by
    rw [show (g z).det = -(N z.1)^2 * (q z).det from sliceMetric_det N q z]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (pos _))) (det z)
  have hQ : smoothEnd Q := smooth_inverseMetric hg fun z => (hl z).ne
  have pQ : FieldPeriodic Q := inverseMetric_periodic pg
  constructor
  · exact residualDensity_smooth hg hQ hl
      (fun i j => contDiff_const.mul (smooth_totalStress e μ hQ hA hu hv i j)) a b
  · apply residualDensity_periodic hg hQ pg pQ _ a b
    exact fun i j t x y h => congrArg ((κ/2)*·) (totalStress_periodic pQ e μ hA hu hv pA pu pv i j t x y h)

#print axioms emkg_residual_regular_periodic
end EMKG.Full.Geometry.Subsidiary
