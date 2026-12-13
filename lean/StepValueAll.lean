import StepValue
import BracketAlong

/-! Smeared constraint values on the entire time slab. The covariant and
ordinary spatial generators agree on the Maxwell constraint surface.
The Gauss statement is exact at each sufficiently fine mesh. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}


variable {l : Scalar} {F K : Observable} {J J' : ℝ → ℝ}

theorem Values.uniform (h : Values τ u F J) :
    TendstoUniformlyOn (fun n t => spacing n^3 * F n t (u n t)) J atTop (Icc 0 τ) := by
  obtain ⟨A,_,P⟩ := h
  have B : Tendsto (fun n => A*spacing n^2) atTop (𝓝 0) := by
    simpa using (spacing_limit.pow 2).const_mul A
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [P,B.eventually (gt_mem_nhds hε)] with n q b t ht
  rw [Real.dist_eq,abs_sub_comm]
  exact (q t ht).trans_lt b

theorem Values.transfer (h : Values τ u F J)
    (x : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, K n t (u n t) = F n t (u n t))
    (y : ∀ t ∈ Icc 0 τ, J' t = J t) : Values τ u K J' := by
  obtain ⟨A,hA,P⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [P,x] with n q r t ht
  rw [r t ht,y t ht]
  exact q t ht

def SmallValue (τ : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)) (F : Observable) :=
  Rate τ (fun n t => spacing n^3 * F n t (u n t))

theorem Values.vanish (h : Values τ u F J) (p : ∀ t ∈ Icc 0 τ, J t = 0) :
    SmallValue τ u F := by
  obtain ⟨A,hA,P⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [P] with n q t ht
  simpa only [p t ht,sub_zero] using q t ht

def dWeight (κ e : ℝ) (b : Axis → Scalar) (f : Fields) : Scalar :=
  fun z => (∑ i, b i z * M κ e f i z) - (∑ i, b i z * f.A i z) * continuumGauss e f z

def ValuesAll (κ e μ τ : ℝ) (f : Fields) (u : ∀ n : ℕ, ℝ → Phase (Grid n)) : Prop :=
  (∀ a, Values τ u (phys κ e μ a) (spatialIntegral (smearing κ e μ a f))) ∧
  (∀ {s : Scalar} (S : Test s),
    Values τ u (hhGen κ e μ S) (spatialIntegral (fun z => s z * ADM.H κ e μ f z))) ∧
  (∀ {b : Axis → Scalar} (B : ∀ i, Test (b i)),
    Values τ u (ccGen κ e μ B) (spatialIntegral (fun z => ∑ i, b i z * M κ e f i z))) ∧
  (∀ {b : Axis → Scalar} (B : ∀ i, Test (b i)),
    Values τ u (ddGen κ e μ B) (spatialIntegral (dWeight κ e b f))) ∧
  (∀ l : Scalar, Values τ u (ggGen e l) (spatialIntegral (fun z => l z * continuumGauss e f z)))

def ZeroAll (κ e μ τ : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)) : Prop :=
  (∀ a, SmallValue τ u (phys κ e μ a)) ∧
  (∀ {s : Scalar} (S : Test s), SmallValue τ u (hhGen κ e μ S)) ∧
  (∀ {b : Axis → Scalar} (B : ∀ i, Test (b i)), SmallValue τ u (ccGen κ e μ B)) ∧
  (∀ {b : Axis → Scalar} (B : ∀ i, Test (b i)), SmallValue τ u (ddGen κ e μ B)) ∧
  (∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ l : Scalar, ggGen e l n t (u n t) = 0)

theorem Along.values (a : Along κ e μ τ f u) : ValuesAll κ e μ τ f u := by
  obtain ⟨_,_,Q⟩ := a.close
  refine ⟨fun d => physical_value a.hk a.he μ d a.hf a.hp Q,
    fun S => hh_value a.hk a.he μ S a.hf a.hp Q,
    fun B => cc_value a.hk a.he μ B a.hf a.hp Q,?_,?_⟩
  · intro b B
    refine (cc_value a.hk a.he μ B a.hf a.hp Q).transfer ?_ ?_
    · filter_upwards [a.grid] with n E t ht
      simp [ddGen,shiftD,PreQ.gaussSum,E t ht]
    · intro t ht
      simp [spatialIntegral,dWeight,a.gauss t ht]
  · intro l
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [a.grid] with n E t ht
    simp [ggGen,PreQ.gaussSum,E t ht,spatialIntegral,a.gauss t ht]

theorem Along.zero_values (a : Along κ e μ τ f u)
    (P : ∀ t ∈ Icc 0 τ, ∀ x, gravityZero κ e μ f (t,x)) : ZeroAll κ e μ τ u := by
  have L (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Spatial) : ADM.H κ e μ f (t,x) = 0 := by
    rw [ADM.H,(P t ht x).1,mul_zero]
  have K (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Spatial) (j : Axis) : M κ e f j (t,x) = 0 := by
    rw [M,(P t ht x).2 j,mul_zero]
  obtain ⟨A,H,C,D,_⟩ := a.values
  refine ⟨fun d => (A d).vanish ?_,fun S => (H S).vanish ?_,
    fun B => (C B).vanish ?_,fun B => (D B).vanish ?_,?_⟩
  · intro t ht
    simp [spatialIntegral,smearing,L t ht,K t ht]
  · intro t ht
    simp [spatialIntegral,L t ht]
  · intro t ht
    simp [spatialIntegral,K t ht]
  · intro t ht
    simp [spatialIntegral,dWeight,K t ht,a.gauss t ht]
  · filter_upwards [a.grid] with n E t ht l
    simp [ggGen,PreQ.gaussSum,E t ht]

#print axioms Values.uniform
#print axioms Along.values
#print axioms Along.zero_values
end EMKG.Full.Algebra
