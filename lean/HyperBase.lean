import TimeJetProlong
import PhysicalMatch
import Antisymmetric

/-! Independent first-order variables. The scalar derivative is covariant.
The magnetic slot has ordered indices, with antisymmetry imposed separately. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}

abbrev Base := V × Plane × Spatial
abbrev Grav := V × (Axis → V)
abbrev Matter := Plane × (Axis → Plane) × Spatial × (Axis → Axis → ℝ)
abbrev Fast := Grav × Matter
abbrev State := Base × Fast

def low (j : OJet) : Base := (j.1.1,j.2.1.1,j.2.2.1.1)
def takeG (j : OJet) : Grav := (j.1.2.1,j.1.2.2.1)
def takeM (j : OJet) : Matter := (j.2.1.2,j.2.2.2.1.2,j.2.2.1.2,j.2.2.2.2)
def takeFast (j : OJet) : Fast := (takeG j,takeM j)

def put (v : Fast) : OJet :=
  ((0,v.1.1,v.1.2,0),(0,v.2.1),(0,v.2.2.2.1),(0,v.2.2.1),v.2.2.2.2)

def connection (e : ℝ) (l : Base) (i : Axis) : Plane :=
  (-(e*l.2.2 i)*l.2.1.2,(e*l.2.2 i)*l.2.1.1)

def embed (e : ℝ) (l : Base) (v : Fast) : OJet :=
  ((l.1,v.1.1,v.1.2,0),(l.2.1,v.2.1),(l.2.2,v.2.2.2.1),
    (0,fun i => v.2.2.1 i - connection e l i),v.2.2.2.2)

def observe (e : ℝ) (j : OJet) : State :=
  (low j,takeG j,j.2.1.2,fun i => j.2.2.2.1.2 i + connection e (low j) i,
    j.2.2.1.2,j.2.2.2.2)

theorem embed_actual (e : ℝ) (f : Fields) (z : SpaceTime) :
    embed e (observe e (fieldJet f z)).1 (observe e (fieldJet f z)).2 = fieldJet f z := by
  simp only [embed,observe,low,takeG,fieldJet,add_sub_cancel_right]

theorem observe_embed (e : ℝ) (l : Base) (v : Fast) : observe e (embed e l v) = (l,v) := by
  simp only [observe,embed,low,takeG,sub_add_cancel]

theorem embed_line (e : ℝ) (l : Base) (v d : Fast) (t : ℝ) :
    embed e l (v + t • d) = embed e l v + t • put d := by
  simp only [embed,put,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,
    Prod.mk_add_mk,Pi.add_apply,Pi.smul_apply,smul_zero,add_zero,add_sub_right_comm]
  rfl

theorem charged_embed (e : ℝ) (l : Base) (w : Plane) (i : Axis) :
    chargedD e (l.2.2 i) l.2.1 (w - connection e l i) = w := by
  ext <;> simp only [chargedD,connection,Prod.fst_sub,Prod.snd_sub] <;> ring

def gd (u v : Grav) : ℝ := ⟪u.1,v.1⟫ + ∑ i, ⟪u.2 i,v.2 i⟫
def md (u v : Matter) : ℝ :=
  dot u.1 v.1 + (∑ i, dot (u.2.1 i) (v.2.1 i)) +
    (∑ i, u.2.2.1 i * v.2.2.1 i) + ∑ i, ∑ j, u.2.2.2 i j * v.2.2.2 i j
def fd (u v : Fast) := gd u.1 v.1 + md u.2 v.2

theorem gd_comm (u v : Grav) : gd u v = gd v u := by simp only [gd,real_inner_comm]
theorem md_comm (u v : Matter) : md u v = md v u := by simp only [md,dot,mul_comm]
theorem fd_comm (u v : Fast) : fd u v = fd v u :=
  congrArg₂ (· + ·) (gd_comm _ _) (md_comm _ _)

theorem fd_odot (j : OJet) (u : Fast) : odot j (put u) = fd (takeFast j) u := by
  simp only [fd,gd,md,takeFast,takeG,takeM,odot,put,dot,Pi.zero_apply,
    Prod.fst_zero,Prod.snd_zero,inner_zero_right,mul_zero,zero_add,Finset.sum_const_zero]
  ring

theorem fd_ext {u v : Fast} (h : ∀ w, fd u w = fd v w) : u = v := by
  have E : put u = put v := by
    apply odot_ext
    intro w
    rw [odot_comm,odot_comm (put v),fd_odot,fd_odot,fd_comm,fd_comm _ v,h]
  exact congrArg takeFast E

theorem md_ext {u v : Matter} (h : ∀ w, md u w = md v w) : u = v := by
  have E : ((0,u) : Fast) = (0,v) :=
    fd_ext (fun w => congrArg (gd 0 w.1 + ·) (h w.2))
  exact congrArg Prod.snd E

theorem fd_add (u v w : Fast) : fd (u+v) w = fd u w + fd v w := by
  simp only [fd,gd,md,dot,Prod.fst_add,Prod.snd_add,Pi.add_apply,inner_add_left,add_mul,
    Finset.sum_add_distrib]
  ring

theorem fd_smul (t : ℝ) (u v : Fast) : fd (t • u) v = t * fd u v := by
  simp only [fd,gd,md,dot,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
    real_inner_smul_left,mul_assoc,← mul_add,← Finset.mul_sum]

#print axioms embed_actual
#print axioms fd_ext
end EMKG.Full.Geometry.Charged.Jets.Hyper
