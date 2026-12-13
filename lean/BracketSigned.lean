import BracketPhysical
import GaugeSource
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
variable {n : ℕ} {t : ℝ} {a d : Smear}
variable {r l : Scalar} {c : Axis → Scalar} {F K L : Observable} {J₁ J₂ : ℝ → ℝ}

theorem Regular.sub (h : Regular e τ u F) (k : Regular e τ u K) :
    Regular e τ u (fun n t z => F n t z - K n t z) := by
  filter_upwards [h,k] with n H K'
  exact fun t ht => (H t ht).sub (K' t ht)

theorem Pairs.left (h : Pairs τ u F L J₁) (k : Pairs τ u K L J₂)
    (hf : Regular e τ u F) (hk : Regular e τ u K) :
    Pairs τ u (fun n t z => F n t z - K n t z) L (fun t => J₁ t - J₂ t) := by
  obtain ⟨A,hA,U⟩ := h
  obtain ⟨B,hB,V⟩ := k
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [U,V,hf,hk] with n X Y R S
  intro t ht
  have E := (abs_sub _ _).trans (add_le_add (X t ht) (Y t ht))
  rw [poisson_eq,poisson_eq] at E
  rw [poisson_eq,field_sub (R t ht).diff (S t ht).diff,omega_sub,add_mul,mul_sub,sub_sub_sub_comm]
  exact E

theorem Pairs.right (h : Pairs τ u L F J₁) (k : Pairs τ u L K J₂)
    (hf : Regular e τ u F) (hk : Regular e τ u K) :
    Pairs τ u L (fun n t z => F n t z - K n t z) (fun t => J₁ t - J₂ t) := by
  obtain ⟨A,hA,U⟩ := h
  obtain ⟨B,hB,V⟩ := k
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [U,V,hf,hk] with n X Y R S
  intro t ht
  have E := (abs_sub _ _).trans (add_le_add (X t ht) (Y t ht))
  rw [poisson_eq,poisson_eq] at E
  rw [poisson_eq,field_sub (R t ht).diff (S t ht).diff,omega_sub_snd,add_mul,mul_sub,sub_sub_sub_comm]
  exact E

theorem Pairs.congr {F' K' : Observable} (h : Pairs τ u F K J₁)
    (E : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      poisson raiseOmega (F' n t) (K' n t) (u n t) = poisson raiseOmega (F n t) (K n t) (u n t))
    (J : ∀ t ∈ Icc 0 τ, J₁ t = J₂ t) : Pairs τ u F' K' J₂ := by
  obtain ⟨A,hA,U⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [U,E] with n x y
  intro t ht
  rw [y t ht,← J t ht]
  exact x t ht

def useFrame (a : Smearing) : Smear := ⟨a.a,a.v,a.A,a.B,a.pos⟩
def up (S : Test s) := useFrame (Smearing.high S)
def down (S : Test s) := useFrame (Smearing.low S)
def unitFrame := useFrame Smearing.unit
def spatial (B : ∀ i, Test (b i)) : Smear := ⟨fun _ => 1,b,Linked.const 1,B,fun _ => one_pos⟩

def hhGen (κ e μ : ℝ) (S : Test s) : Observable :=
  fun n t z => phys κ e μ (up S) n t z - phys κ e μ (down S) n t z

def ccGen (κ e μ : ℝ) (B : ∀ i, Test (b i)) : Observable :=
  fun n t z => phys κ e μ (spatial B) n t z - phys κ e μ unitFrame n t z

def link (e : ℝ) (b : Axis → Scalar) (n : ℕ) (t : ℝ) (y : Phase (Grid n)) (x : Grid n) : ℝ :=
  ∑ i, b i (t,location n x) * ((Real.sin (e * spacing n * y.2.1.1 i x) +
    Real.sin (e * spacing n * y.2.1.1 i ((moves n i).symm x))) / (2 * e * spacing n))

theorem link_smooth (e : ℝ) (b : Axis → Scalar) (n : ℕ) (t : ℝ) :
    ContDiff ℝ ∞ (link e b n t) := by
  apply contDiff_pi.mpr
  intro x
  unfold link
  fun_prop

def ddGen (κ e μ : ℝ) (B : ∀ i, Test (b i)) : Observable :=
  fun n t => shiftD (moves n) (spacing n) e (ccGen κ e μ B n t) (link e b n t)

def ggGen (e : ℝ) (l : Scalar) : Observable :=
  fun n t => gaussSum (moves n) (spacing n) e (fun x => l (t,location n x))

#print axioms Pairs.right
end EMKG.Full.Algebra
