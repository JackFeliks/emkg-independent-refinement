import ConstraintBrackets
import ConstraintUniqueGowdy
import ConstraintPlanarPropagation

/-! From four types of instantaneous Hamiltonian identities to a common
slab with all constraints, including all derivatives at both endpoints. -/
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

theorem instant_of_law (he : e ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0) :
    ∀ t ∈ Icc 0 T, Instant κ e μ f t := by
  have K := (variational_iff κ e μ f hf hp T).mp law
  have Z := gauss_constant e T f hf (gauss_rate_zero κ e μ T he f hf hp K)
  intro t ht x
  refine ⟨K t ht x,?_⟩
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  rw [continuumGauss_periodic e hf hp t x y hxy,Z t ht y hy,G]

/-- Joint conclusion. Time analyticity is not needed to prove flatness. -/
theorem hamiltonian_jets (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x))
    (Q : Brackets κ e μ f) :
    GravityJets κ e μ f ∧ ∀ k, Flat k (πN f) ∧ ∀ i, Flat k (πB f i) := by
  have S := simultaneous ht hf Q
    (fun t h => instant_of_law he hf hp law G t (Ioo_subset_Icc_self h)) init
  have V (z) : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have O := volume_smooth hf
  refine ⟨?_,fun k => ⟨(S k).lapseMomentum.flat,fun i => ((S k).shiftMomentum i).flat⟩⟩
  intro k x
  constructor
  · exact Planar.unweight (H_smooth κ e μ hf) (O.neg.div_const κ)
      (fun z => div_ne_zero (neg_ne_zero.mpr (V z)) hk) (fun _ => rfl)
        k (S (k+1)).normal.flat x
  · intro j
    exact Planar.unweight (M_smooth κ e hf j)
      (((contDiff_const (c:=(-2:ℝ))).mul O).div_const κ)
      (fun z => div_ne_zero (mul_ne_zero (by norm_num) (V z)) hk)
        (fun _ => rfl) k ((S (k+1)).tangential j).flat x

theorem primary_propagate (hf : RegularFields f) (hp : PeriodicFields f) (ht : 0 < T)
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x))
    (J : ∀ k, Flat k (πN f) ∧ ∀ i, Flat k (πB f i)) :
    ∃ τ ∈ Ioc 0 T, ∀ t ∈ Icc 0 τ, ∀ x : Spatial, primaryZero f (t,x) := by
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ {z | AnalyticAt ℝ (fieldValue f) z} := by
    rintro ⟨t,x⟩ ⟨(rfl : t = 0),hx⟩
    exact A x hx
  obtain ⟨I,U,hI,_,hi,hu,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (isOpen_analyticAt ℝ (fieldValue f)) incl
  have E := hI.mem_nhds (singleton_subset_iff.mp hi)
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds E)
  let τ := min r T
  have p := lt_min hr ht
  refine ⟨τ,⟨p,min_le_right _ _⟩,?_⟩
  intro t hτ x
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  unfold primaryZero
  rw [hp.P t x y hxy]
  have all {c : Scalar} (hc : ContDiff ℝ ∞ c)
      (ac : ∀ z, ContDiffAt ℝ ω f.P z → ContDiffAt ℝ ω c z)
      (hz : ∀ k, Flat k c) : c (t,y) = 0 := by
    have X : AnalyticOnNhd ℝ (fun s : ℝ => c (s,y)) (Icc 0 τ) := by
      intro s hs
      have g : ContDiffAt ℝ ω (fun u : ℝ => (u,y)) s :=
        contDiffAt_id.prodMk contDiffAt_const
      have K : AnalyticAt ℝ (fieldValue f) (s,y) :=
        inc ⟨hsub ⟨hs.1,hs.2.trans (min_le_left _ _)⟩,hu hy⟩
      exact ((ac (s,y) K.contDiffAt.fst.snd).comp s g).analyticAt
    have Y (k) : iteratedDeriv k (fun s : ℝ => c (s,y)) 0 = 0 := by
      rw [scalar_iterated hc]
      exact hz (k+1) k (Nat.lt_succ_self k) y
    exact analytic_flat_zero isPreconnected_Icc (left_mem_Icc.mpr p.le) X Y hτ
  exact ⟨all (πN_smooth hf) (fun _ h => cd_N h) (fun k => (J k).1),
    fun i => all (πB_smooth hf i) (fun _ h => cd_shift h i) (fun k => (J k).2 i)⟩

theorem propagate (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x))
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x))
    (Q : Brackets κ e μ f) : ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f := by
  obtain ⟨J,K⟩ := hamiltonian_jets hk he ht hf hp law G init Q
  obtain ⟨s,a,b⟩ := J.propagate hf hp ht A
  obtain ⟨r,c,d⟩ := primary_propagate hf hp a.1 A K
  refine ⟨r,⟨c.1,c.2.trans a.2⟩,constraints_on_of_pointwise c.1 hf ?_⟩
  intro t h x
  have p : t ∈ Icc 0 s := ⟨h.1,h.2.trans c.2⟩
  exact ⟨b t p x,d t h x,(instant_of_law he hf hp law G t ⟨p.1,p.2.trans a.2⟩ x).2⟩

#print axioms hamiltonian_jets
#print axioms propagate

end ADM

end EMKG.Full.Geometry.Charged.Jets
