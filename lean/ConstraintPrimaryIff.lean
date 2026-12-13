import ConstraintLapseRate
import ConstraintEndpoint

/-! Primary momentum jets characterize local constraint propagation along
an analytic Hamiltonian development. At finite order the primary equations
recover the secondary jets with a loss of just one time derivative. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact
open scoped Matrix ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f : Fields}

private theorem zero_of_flat {n : ℕ} {u : Scalar} (hu : ContDiff ℝ ∞ u) (h : Flat n u) :
    Z n u := by
  refine ⟨hu,contDiff_const,?_,False.elim⟩
  intro k hk x
  rw [scalar_zero_D]
  exact h k hk x

private theorem recover {n : ℕ} {u v : Scalar} (ht : 0 < T)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (E : ∀ t ∈ Ioo 0 T, Instant κ e μ f t)
    (Q : ModDriver κ e μ f u (fun z => (-1:ℝ)*v z))
    (p : Z n (πN f)) (s : ∀ i, Z n (πB f i)) (U : Flat (n+1) u) : Flat n v := by
  obtain ⟨r,R,B⟩ := Q
  have D : Flat n (dt u) := fun k hk x => U (k+1) (Nat.succ_lt_succ hk) x
  have K := (R.zero_of p s).add
    (Z.mul (contDiff_const (c:=(-1:ℝ))) (zero_of_flat (smooth_dt hu) D))
  have C : Contact n v (fun z => r z + (-1:ℝ)*dt u z) := by
    apply contact_of_open hv (Linked.left K) ht
    intro t h x
    rw [B t (E t h) x]
    ring
  exact fun k hk x => (C k hk x).trans (K.flat k hk x)

/-- A finite-order implication valid for smooth developments. -/
theorem primary_gravity_order (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0) (k : ℕ)
    (P : Flat (k+2) (πN f) ∧ ∀ i, Flat (k+2) (πB f i)) (x : Spatial) :
    D k (hamC κ e μ f) (0,x) = 0 ∧ ∀ j, D k (momC κ e f j) (0,x) = 0 := by
  have E : ∀ t ∈ Ioo 0 T, Instant κ e μ f t :=
    fun t h => instant_of_law he hf hp law G t (Ioo_subset_Icc_self h)
  have p : Z (k+1) (πN f) := zero_of_flat (πN_smooth hf)
    (fun i hi => P.1 i (Nat.lt_succ_of_lt hi))
  have s (j : Axis) : Z (k+1) (πB f j) := zero_of_flat (πB_smooth hf j)
    (fun i hi => P.2 j i (Nat.lt_succ_of_lt hi))
  have V (z) : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have O := volume_smooth hf
  constructor
  · have F := recover ht (πN_smooth hf) (H_smooth κ e μ hf) E (lapse_mod_driver hk hf) p s P.1
    exact Planar.unweight (H_smooth κ e μ hf) (O.neg.div_const κ)
      (fun z => div_ne_zero (neg_ne_zero.mpr (V z)) hk) (fun _ => rfl) k F x
  · intro j
    have F := recover ht (πB_smooth hf j) (M_smooth κ e hf j) E
      (shift_mod_driver hk hf j) p s (P.2 j)
    exact Planar.unweight (M_smooth κ e hf j)
      (((contDiff_const (c:=(-2:ℝ))).mul O).div_const κ)
      (fun z => div_ne_zero (mul_ne_zero (by norm_num) (V z)) hk) (fun _ => rfl) k F x

theorem primary_gravity_jets (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (P : ∀ k, Flat k (πN f) ∧ ∀ i, Flat k (πB f i)) : GravityJets κ e μ f :=
  fun k => primary_gravity_order hk he ht hf hp law G k (P (k+2))

theorem primary_iff (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) :
    (∀ k, Flat k (πN f) ∧ ∀ i, Flat k (πB f i)) ↔ ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f := by
  constructor
  · intro P
    have J := primary_gravity_jets hk he ht hf hp law G P
    obtain ⟨s,a,b⟩ := J.propagate hf hp ht A
    obtain ⟨r,c,d⟩ := primary_propagate hf hp a.1 A P
    refine ⟨r,⟨c.1,c.2.trans a.2⟩,constraints_on_of_pointwise c.1 hf ?_⟩
    intro t h x
    have p : t ∈ Icc 0 s := ⟨h.1,h.2.trans c.2⟩
    exact ⟨b t p x,d t h x,(instant_of_law he hf hp law G t ⟨p.1,p.2.trans a.2⟩ x).2⟩
  · rintro ⟨τ,h,C⟩ k
    exact ⟨fun i _ x => scalar_slab_D (πN_smooth hf) h.1
        (fun t ht y => (C.actual t ht y).2.1.1) i 0 ⟨le_rfl,h.1.le⟩ x,
      fun j i _ x => scalar_slab_D (πB_smooth hf j) h.1
        (fun t ht y => (C.actual t ht y).2.1.2 j) i 0 ⟨le_rfl,h.1.le⟩ x⟩

#print axioms primary_gravity_order
#print axioms primary_gravity_jets
#print axioms primary_iff
end EMKG.Full.Geometry.Charged.Jets.ADM

