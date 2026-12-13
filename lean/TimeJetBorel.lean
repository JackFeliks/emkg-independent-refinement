import TimeJetSum
import TimeJetCutoff
import TimeJetRescale

/-! A periodic Borel realization for arbitrary smooth canonical coefficients. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

set_option synthInstance.maxSize 8192

theorem localized_term (n : ℕ) {a : Spatial → CanonicalPoint} (ha : ContDiff ℝ ∞ a)
    (hp : FieldPeriodic (fun z : SpaceTime => a z.2)) :
    ∃ u : SpaceTime → CanonicalPoint, ContDiff ℝ ∞ u ∧ FieldPeriodic u ∧
    (∀ k < n, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ (1/2:ℝ)^n) ∧
    (∀ k : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ M) ∧
    (∀ k x, D k u (0,x) = if k=n then a x else 0) := by
  obtain ⟨H,hs,hper,hb,h⟩ := cutoff n ha hp
  obtain ⟨r,hr,b⟩ := rescale n hs hb
  let u := fun z : SpaceTime => (r^n) • H (z.1/r,z.2)
  have su : ContDiff ℝ ∞ u := (contDiff_const (c := r^n)).smul
    (hs.comp ((contDiff_fst.div_const r).prodMk contDiff_snd))
  have pu : FieldPeriodic u := by
    intro t x y hxy
    simp only [u,hper (t/r) x y hxy]
  refine ⟨u,su,pu,b.1,b.2,?_⟩
  let v := fun z : SpaceTime => (z.1^n/(n.factorial:ℝ)) • a z.2
  have E : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x : Spatial, u (t,x) = v (t,x) := by
    have tend : Tendsto (fun t : ℝ => t/r) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_id (x:=(0:ℝ))).div_const r
        |>.tendsto
    filter_upwards [tend.eventually h] with t ht
    intro x
    simp only [u,v,ht x,smul_smul,div_pow]
    congr 1
    field_simp
  intro k x
  exact (contact_of_germ E (k+1) k (Nat.lt_succ_self k) x).trans (monomial_D n k ha x)

theorem borel (a : ℕ → Spatial → CanonicalPoint) (hs : ∀ n, ContDiff ℝ ∞ (a n))
    (hp : ∀ n, FieldPeriodic (fun z : SpaceTime => a n z.2)) :
    ∃ v : SpaceTime → CanonicalPoint, ContDiff ℝ ∞ v ∧ FieldPeriodic v ∧
      ∀ n x, D n v (0,x) = a n x := by
  choose u su pu ht hb c using fun n => localized_term n (hs n) (hp n)
  obtain ⟨s,h⟩ := smooth_series u su ht hb
  refine ⟨fun z => ∑' n, u n z,s,?_,?_⟩
  · intro t x y hxy
    exact tsum_congr fun n => pu n t x y hxy
  · intro k x
    rw [h,tsum_eq_single k (fun n hn => by rw [c,if_neg (Ne.symm hn)]),c,if_pos rfl]

#print axioms borel
end EMKG.Full.Geometry.Charged.Jets
