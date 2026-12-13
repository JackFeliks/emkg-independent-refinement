import HyperMatter
import InitialDataLift

/-! The advected Maxwell and scalar subsystem uses the zero-shift
Hessian, positive on all ordered magnetic tensors. For comparison, the
unmodified Hessian is positive on the timelike antisymmetric subspace. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


def signed (u : Matter) : MatterLift.Signed :=
  ((0,u.2.2.1),(0,u.2.1),u.2.2.2)

def duplicate (u : Matter) : Jet := (0,0,(0,u.1),signed u,signed u)

def skew (u : Matter) : Prop := ∀ i j, u.2.2.2 i j + u.2.2.2 j i = 0

private theorem dup_ne {u : Matter} (h : u ≠ 0) : duplicate u ≠ 0 := by
  intro H
  exact h (congrArg (fun w : Jet => (w.2.2.1.2,w.2.2.2.1.2.1.2,w.2.2.2.1.1.2,
    w.2.2.2.1.2.2)) H)

theorem duplicate_eq (X : V) (u : Matter) :
    md (mAction X u) u =
      2 * mat 0 0 (0,(X,0),(duplicate u).2.2) := by
  have P (i) : MatterLift.scalarReadout 0 0 0 0 (u.2.1 i) = u.2.1 i := by
    rw [charged_zero]
    ext <;> simp [chargedD]
  simp only [mAction,md_add,rest_pair,mixed_pair,matForm,transportForm,mat,
    MatterLift.localEnergy,duplicate,signed,MatterLift.orientedEnergy,Pi.zero_apply,
    P,magnetic_zero,neg_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
  ring

theorem mAction_pos (hq : (q X).PosDef) (hn : 0 < N X) (ht : Timelike X)
    (u : Matter) (sk : skew u) (hu : u ≠ 0) : 0 < md (mAction X u) u := by
  rw [duplicate_eq]
  exact mul_pos (by norm_num) (principal_skew 0 0 (0,(X,0),0) (duplicate u) hq hn ht
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ⟨sk,sk⟩ (dup_ne hu))

theorem rest_pos (hq : (q X).PosDef) (hn : 0 < N X)
    (u : Matter) (hu : u ≠ 0) : 0 < md (rest X u) u := by
  let Z := packInitial (q X,N X,0)
  have Q : q Z = q X := q_packInitial _ (q_symmetric X) _ _
  have N0 : N Z = N X := by simp [Z]
  have B : shift Z = 0 := by simp [Z]
  have S : SmallShift Z := by
    rw [SmallShift,B,Matrix.mulVec_zero,dotProduct_zero,mul_zero,N0]
    exact sq_pos_of_pos hn
  have M : md (mAction Z u) u = md (rest X u) u := by
    rw [mAction,md_add,rest_pair,mixed_pair,rest_pair]
    simp [matForm,transportForm,B,vol,inv,Q,N0]
  rw [← M,duplicate_eq]
  have Zq : (q Z).PosDef := Q.symm ▸ hq
  have Zn : 0 < N Z := N0.symm ▸ hn
  exact mul_pos (by norm_num) (principal_positive 0 0 (0,(Z,0),0) (duplicate u) Zq Zn S
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (dup_ne hu))

#print axioms rest_pos
#print axioms mAction_pos
end EMKG.Full.Geometry.Charged.Jets.Hyper
