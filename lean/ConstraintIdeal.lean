import ConstraintPropagation

/-! A finite algebra of error terms. Only lapse and shift momenta are
generators. Spatial derivatives preserve order, time derivatives do not. -/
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

abbrev Scalar := SpaceTime → ℝ
def πN (f : Fields) : Scalar := fun z => N (f.P z)
def πB (f : Fields) (i : Axis) : Scalar := fun z => shift (f.P z) i
def lapse (f : Fields) : Scalar := fun z => N (f.X z)
def beta (f : Fields) (i : Axis) : Scalar := fun z => shift (f.X z) i
def volume (f : Fields) : Scalar := fun z => vol (f.X z)

def H (κ e μ : ℝ) (f : Fields) : Scalar :=
  fun z => -volume f z / κ * hamC κ e μ f z
def M (κ e : ℝ) (f : Fields) (i : Axis) : Scalar :=
  fun z => -2 * volume f z / κ * momC κ e f i z
def raised (κ e : ℝ) (f : Fields) (i : Axis) : Scalar :=
  fun z => ∑ j, inv (f.X z) i j * M κ e f j z

theorem volume_smooth {f : Fields} (hf : RegularFields f) : ContDiff ℝ ∞ (volume f) :=
  contDiff_iff_contDiffAt.mpr fun z => cd_vol hf.X.contDiffAt (hf.det z)

inductive Driver (f : Fields) : Scalar → Prop where
  | zero : Driver f 0
  | normal : Driver f (πN f)
  | tangential (i : Axis) : Driver f (πB f i)
  | add {a b : Scalar} : Driver f a → Driver f b → Driver f (fun z => a z + b z)
  | mul {a b : Scalar} : ContDiff ℝ ∞ a → Driver f b → Driver f (fun z => a z * b z)
  | spatial {a : Scalar} (i : Axis) : Driver f a → Driver f (dx a i)

def Z (n : ℕ) (u : Scalar) := Linked n False u 0

namespace Z
variable {n : ℕ} {a b : Scalar}

theorem zero : Z n 0 :=
  ⟨contDiff_const,contDiff_const,fun _ _ _ => rfl,False.elim⟩

theorem add (h : Z n a) (k : Z n b) : Z n (fun z => a z + b z) := by
  have E := Linked.add h k
  simp only [Pi.zero_apply,zero_add] at E
  exact E

theorem mul (ha : ContDiff ℝ ∞ a) (h : Z n b) : Z n (fun z => a z * b z) := by
  have K : Linked n False a a := ⟨ha,ha,fun _ _ _ => rfl,False.elim⟩
  have E := K.mul h
  simp only [Pi.zero_apply,mul_zero] at E
  exact E

theorem spatial (h : Z n a) (i : Axis) : Z n (dx a i) := by
  have D : (fun z => spatialD (0 : Scalar) z i) = 0 := by funext z; simp [spatialD]
  have E := Linked.spatial h i
  rw [D] at E
  exact E

theorem sum {v : Axis → Scalar} (h : ∀ i, Z n (v i)) : Z n (fun z => ∑ i, v i z) := by
  have E := Linked.sum (v:=fun _ => 0) h
  simp only [Pi.zero_apply,Finset.sum_const_zero] at E
  exact E

theorem next {T : ℝ} (hT : 0 < T) (ha : ContDiff ℝ ∞ a)
    (init : ∀ x : Spatial, a (0,x)=0) (h : Z n b)
    (eq : ∀ t ∈ Ioo 0 T, ∀ x : Spatial, dt a (t,x) = b (t,x)) : Z (n+1) a := by
  refine ⟨ha,contDiff_const,?_,False.elim⟩
  apply Contact.extend _ init
  rw [show dt (0 : Scalar) = 0 by funext z; simp [dt]]
  exact (contact_of_open (smooth_dt ha) (Linked.left h) hT eq n).trans (Linked.agrees h)

theorem flat (h : Z n a) : Flat n a := by
  intro k hk x
  exact (Linked.agrees h k hk x).trans (congrFun (scalar_zero_D k) _)
end Z

theorem Driver.zero_of {f : Fields} {r : Scalar} {n : ℕ} (h : Driver f r)
    (hn : Z n (πN f)) (hb : ∀ i, Z n (πB f i)) : Z n r := by
  induction h with
  | zero => exact Z.zero
  | normal => exact hn
  | tangential i => exact hb i
  | add _ _ u v => exact u.add v
  | mul h _ v => exact Z.mul h v
  | spatial i _ v => exact v.spatial i

end ADM

end EMKG.Full.Geometry.Charged.Jets
