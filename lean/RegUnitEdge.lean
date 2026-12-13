import RegSeed
import RegLowValue
import UCOps
import ChargedInitSpatial

/-! The original scalar-momentum repair is a signed length error of a
smooth periodic canonical profile. Its edge gain uses the existing
mixed derivative bound, including across grid seams. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Filter Set PositiveStep Length
open scoped ContDiff Topology
set_option maxHeartbeats 700000
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 70000
set_option synthInstance.maxSize 10240

namespace UnitEdge
-- Local version of the private signed identity from GaussSampling.
private def electricProfile (f : Fields) (p : SignedPoint) : ℝ :=
  ∑ i, signedQuotient (f.E i) (direction i) (p.1/2,p.2)

private theorem electricProfile_smooth (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (electricProfile f) := by
  apply ContDiff.sum
  intro i _
  exact (signedQuotient_smooth (hf.E i) _).comp
    (by fun_prop : ContDiff ℝ ∞ (fun p : SignedPoint => (p.1/2,p.2)))

private theorem centered_electric {g : SpaceTime → ℝ} (hg : ContDiff ℝ ∞ g)
    (w z : SpaceTime) (h : ℝ) (hh : h ≠ 0) :
    (g (z + (h/2) • w) - g (z + (-h/2) • w)) / h =
      (2 : ℝ)⁻¹ • (signedQuotient g w (h/2,z) + signedQuotient g w (-h/2,z)) := by
  rw [signedQuotient_ne hg _ _ _ (div_ne_zero hh (by norm_num)),
    signedQuotient_ne hg _ _ _ (div_ne_zero (neg_ne_zero.mpr hh) (by norm_num))]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem gauss_error_eq (e : ℝ) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) (n : ℕ) (t : ℝ) (x : Grid n) :
    Repair.Midpoint.Gauge.density (moves n) (spacing n) e (samplePhase f n t).2 x -
        continuumGauss e f (t,location n x) =
      signedError (spacing n) (fun s => electricProfile f (s,t,location n x)) := by
  let z : SpaceTime := (t,location n x)
  let E := (samplePhase f n t).2.2.1
  let charge := e * Repair.Midpoint.charge (f.p z) (f.φ z)
  change ((∑ i, (E i x - E i ((moves n i).symm x)) / spacing n) + charge) -
    ((∑ i, spatialD (f.E i) z i) + charge) = _
  rw [add_sub_add_right_eq_sub]
  simp only [signedError, electricProfile, zero_div, signedQuotient_zero, spatialD,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  apply congrArg (fun r : ℝ => r - ∑ i, fderiv ℝ (f.E i) z (direction i))
  apply Finset.sum_congr rfl
  intro i _
  have minus : E i ((moves n i).symm x) =
      f.E i (z + (-spacing n/2) • direction i) :=
    congrArg (fun j : OJet => j.2.2.1.2 i) (oProfile_sample f hf hp n t false x)
  rw [minus]
  exact centered_electric (hf.E i) (direction i) z (spacing n)
    (Repair.ProductWords.step_pos _).ne'

private def correction (e : ℝ) (f : Fields) (p : StagePoint) : CanonicalPoint :=
  (0,0,0,pStep (electricProfile f (p.1,p.2.1,p.2.2.2)/e) (f.φ (p.2.1,p.2.2.2)))

private theorem smooth (e : ℝ) (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (correction e f) := by
  have E := electricProfile_smooth f hf
  have V := hf.φ
  unfold correction pStep
  fun_prop

private theorem periodic (e : ℝ) (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (s : ℝ) : PeriodicBox (fun p => correction e f (s,p)) := by
  intro t h x y hxy
  have E : electricProfile f (s,t,x) = electricProfile f (s,t,y) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact signedQuotient_periodic (hf.E i) (hp.E i) (direction i) (s/2) t x y hxy
  simp only [correction,E,hp.φ t x y hxy]

private theorem at_site (e : ℝ) (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (hz : ∀ x ∈ cube, continuumGauss e f (0,x)=0) (n : ℕ) (x : Grid n) :
    (signedError (spacing n) (fun s => correction e f (s,sampleAt n 0 x))).2.2.2 =
      pStep (rawGauss e (samplePhase f n 0) x/e) ((samplePhase f n 0).2.1.2 x) := by
  have H := gauss_error_eq e f hf hp n 0 x
  rw [hz _ (location_box n x),sub_zero] at H
  rw [rawGauss,H]
  change _ = pStep _ (f.φ (0,location n x))
  have alg (u v w : ℝ) (φ : Repair.Midpoint.Plane) :
      (2:ℝ)⁻¹ • (pStep (u/e) φ + pStep (v/e) φ) - pStep (w/e) φ =
        pStep (((2:ℝ)⁻¹ • (u+v)-w)/e) φ := by
    ext <;> simp [pStep,Prod.smul_mk,Prod.mk_add_mk] <;> ring
  exact alg (electricProfile f (spacing n,0,location n x))
    (electricProfile f (-spacing n,0,location n x))
    (electricProfile f (0,0,location n x)) (f.φ (0,location n x))

private theorem length_bound (e : ℝ) (f : Fields) (hf : RegularFields f) :
    ∃ B : ℝ, 0 ≤ B ∧ LengthBound 0 B (correction e f) := by
  have h := smooth e f hf
  have h' : ContDiff ℝ ∞ (lengthD (correction e f)) :=
    (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const
  have h'' : ContDiff ℝ ∞ (lengthD (lengthD (correction e f))) :=
    (contDiff_infty_iff_fderiv.mp h').2.clm_apply contDiff_const
  obtain ⟨B,hB,K⟩ := uniform_length 0 (fun _ : Unit => correction e f)
    (fun _ => h) (UC.fixed 1 h'')
  exact ⟨B,hB,K ()⟩

end UnitEdge

open UnitEdge

theorem initialGrid_edges (e : ℝ) (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (hz : ∀ x ∈ cube, continuumGauss e f (0,x)=0) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ n in atTop, ∀ i : Fin 3,
      observedRms (moves n) (spacing n) (Selector.translate (Repair.ProductWords.axis (n+1) i)
        (initialGrid e f n - samplePhase f n 0) - (initialGrid e f n - samplePhase f n 0)) ≤
          F * spacing n ^ 3 := by
  obtain ⟨B,hB,K⟩ := length_bound e f hf
  refine ⟨B,hB,?_⟩
  filter_upwards [spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro i
  have pos : 0 < spacing n := Repair.ProductWords.step_pos _
  let a := Repair.ProductWords.axis (n+1) i
  let v := samplePhase f n 0
  let q := fun x => pStep (rawGauss e v x/e) (v.2.1.2 x)
  have bd (x : Grid n) : ‖q (a+x) - q x‖ ≤ B * spacing n ^ 3 := by
    have H := signed_edge_value 0 B hB _ (UnitEdge.smooth e f hf) (UnitEdge.periodic e f hf hp)
      n 0 (le_of_lt hn) ⟨le_rfl,le_rfl⟩ i K x
    have D := (norm_prod_le_iff.mp (norm_prod_le_iff.mp (norm_prod_le_iff.mp H).2).2).2
    simp only [Prod.snd_sub,at_site e f hf hp hz] at D
    exact D
  have eq : Selector.translate a ((0,0,0,q) : Phase (Grid n)) - (0,0,0,q) =
      (0,0,0,fun x => q (a+x) - q x) := by
    ext <;> simp [Selector.translate,Algebra.site,fromSites]
  rw [initialGrid, projected_difference]
  change observedRms (moves n) (spacing n) (Selector.translate a (0,0,0,q) - (0,0,0,q)) ≤ _
  rw [eq]
  apply (observed_sq_iff _ _ _ (by positivity : 0 ≤ B * spacing n ^ 3)).mpr
  refine (Finset.sum_le_sum (g := fun _ => (B * spacing n ^ 3)^2) (fun x _ => ?_)).trans ?_
  · rw [momentum_jet]
    exact pow_le_pow_left₀ (norm_nonneg _) (bd x) 2
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
#print axioms initialGrid_edges
end EMKG.Full.Geometry.Charged
