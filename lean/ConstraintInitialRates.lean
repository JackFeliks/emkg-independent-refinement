import ConstraintLapseRate
import ConstraintEndpoint

/-! Initial rates of all four primary constraints on either charged
development. The second derivatives reduce to the first derivatives
of the secondary constraints without assuming their propagation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set ConstraintContact
open scoped ContDiff
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

variable {b f : Fields} {T : ℝ}

private theorem initial_Z {a : Scalar} (ha : ContDiff ℝ ∞ a)
    (init : ∀ x : Spatial, a (0,x) = 0) : Z 1 a := by
  refine ⟨ha,contDiff_const,?_,False.elim⟩
  intro i hi x
  have E : i = 0 := by omega
  subst i
  exact init x

private theorem initial_vanish (h : ChargedEndpoint b f T) : Vanish 1 2 1 f 1 := by
  refine ⟨initial_Z (H_smooth 1 2 1 h.hf) ?_,fun i => initial_Z (M_smooth 1 2 h.hf i) ?_,
    initial_Z (πN_smooth h.hf) (fun x => (h.init x).2.1),
    fun i => initial_Z (πB_smooth h.hf i) (fun x => (h.init x).2.2 i)⟩
  · intro x
    simp only [H,(h.init x).1.1,mul_zero]
  · intro x
    simp only [M,(h.init x).1.2,mul_zero]

private theorem initial_instant (h : ChargedEndpoint b f T) :
    ∀ t ∈ Ioo 0 T, Instant 1 2 1 f t :=
  fun t ht => instant_of_law (by norm_num) h.hf h.hp h.law h.G t (Ioo_subset_Icc_self ht)

private theorem primary_Z (h : ChargedEndpoint b f T) :
    Z 2 (πN f) ∧ ∀ i, Z 2 (πB f i) := by
  have a := initial_vanish h
  have E := initial_instant h
  exact ⟨a.advance h.ht (πN_smooth h.hf) (lapse_mod_driver one_ne_zero h.hf) E
    (fun x => (h.init x).2.1) (Z.mul contDiff_const a.normal),
    fun i => a.advance h.ht (πB_smooth h.hf i) (shift_mod_driver one_ne_zero h.hf i) E
      (fun x => (h.init x).2.2 i) (Z.mul contDiff_const (a.tangential i))⟩

theorem primary_two (h : ChargedEndpoint b f T) :
    Flat 2 (πN f) ∧ ∀ i, Flat 2 (πB f i) :=
  ⟨(primary_Z h).1.flat,fun i => ((primary_Z h).2 i).flat⟩

private theorem second (h : ChargedEndpoint b f T) {u v : Scalar}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (Q : ModDriver 1 2 1 f u (fun z => (-1:ℝ) * v z)) (x : Spatial) :
    D 2 u (0,x) = - D 1 v (0,x) := by
  obtain ⟨r,R,B⟩ := Q
  obtain ⟨n,s⟩ := primary_Z h
  have zr := R.zero_of n s
  have hr := Linked.left zr
  have E : ∀ t ∈ Ioo 0 T, ∀ y : Spatial, dt u (t,y) = -v (t,y) + r (t,y) := by
    intro t ht y
    simpa only [neg_one_mul] using B t (initial_instant h t ht) y
  have K := contact_of_open (smooth_dt hu) (hv.neg.add hr) h.ht E 2 1 (by decide) x
  have J := (Gowdy.line_derivative (hv.neg.add hr) (0,x) timeAxis).unique
    ((Gowdy.line_derivative hv (0,x) timeAxis).neg.fun_add
      (Gowdy.line_derivative hr (0,x) timeAxis))
  have Zr : dt r (0,x) = 0 := zr.flat 1 (by decide) x
  change dt (fun z => -v z + r z) (0,x) = -dt v (0,x) + dt r (0,x) at J
  rw [Zr,add_zero] at J
  exact K.trans J

theorem primary_second (h : ChargedEndpoint b f T) (x : Spatial) :
    D 2 (πN f) (0,x) = - D 1 (H 1 2 1 f) (0,x) ∧
    ∀ i, D 2 (πB f i) (0,x) = - D 1 (M 1 2 f i) (0,x) :=
  ⟨second h (πN_smooth h.hf) (H_smooth 1 2 1 h.hf)
    (lapse_mod_driver one_ne_zero h.hf) x,
   fun i => second h (πB_smooth h.hf i) (M_smooth 1 2 h.hf i)
    (shift_mod_driver one_ne_zero h.hf i) x⟩

#print axioms primary_two
#print axioms primary_second
end EMKG.Full.Geometry.Charged.Jets.ADM
