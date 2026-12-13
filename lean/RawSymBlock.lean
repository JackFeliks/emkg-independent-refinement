import RawSymMatter
import RawSystem

/-! Block form of the principal symbol. The new lower-slot transport
acts on X alone. The fast gravitational symbol remains unchanged. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}

def jointMatrix (κ : ℝ) (X : V) (ξ : Spatial) (M : Matter → Matter) (u : State) : State :=
  ((drift X ξ • u.1.1,0,0),backG κ X (gSymbol X ξ (liftG κ X u.2.1)),M u.2.2)

def rawMatrix (κ : ℝ) (X : V) (ξ : Spatial) :=
  jointMatrix κ X ξ (fun u => mScatter ξ (mAction X u))

def projectedMatrix (κ : ℝ) (X : V) (ξ : Spatial) :=
  jointMatrix κ X ξ (projectedMatter X ξ)

theorem raw_rank (κ : ℝ) (X : V) (ξ : Spatial) (u : State) :
    rawOperator κ X (fun i => ξ i • u) = rawMatrix κ X ξ u := by
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)
  · change (∑ i, shift X i • ξ i • u.1.1) = drift X ξ • u.1.1
    rw [drift,Finset.sum_smul]
    exact sum_congr rfl fun _ _ => (mul_smul _ _ _).symm
  · have L (i) : liftG κ X (ξ i • u.2.1) = ξ i • liftG κ X u.2.1 :=
      congrArg Prod.fst (lift_smul κ X (ξ i) u.2)
    change backG κ X (gDiff X (fun i => liftG κ X (ξ i • u.2.1))) = _
    simp only [L]
    exact congrArg (backG κ X) (congrArg Prod.fst (principal_rank X ξ (lift κ X u.2)))
  · change mRate (fun i => mAction X (ξ i • u.2.2)) = mScatter ξ (mAction X u.2.2)
    simp only [mAction_smul,mRate,mScatter,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
      smul_eq_mul,mul_sub]

theorem raw_symbol (κ e μ : ℝ) (s : State) (ξ : Spatial) (u : State) :
    rawRHS κ e μ s (fun i => ξ i • u) = rawSource κ e μ s + rawMatrix κ s.1.1 ξ u := by
  rw [rawRHS,raw_rank]

def core (u : State) : State := (u.1,u.2.1,0)

def jointMetric (κ : ℝ) (X : V) (B : Matter → Matter → ℝ) (u v : State) :=
  metric κ X (core u) (core v) + B u.2.2 v.2.2

def rawMetric (κ : ℝ) (X : V) :=
  jointMetric κ X (fun u v => md (mAction X u) v)

def extendedMetric (κ : ℝ) (X : V) :=
  jointMetric κ X (extendedMatter X)

variable {B : Matter → Matter → ℝ}

theorem joint_symm (κ : ℝ) (X : V) (H : ∀ a b, B a b = B b a) (u v : State) :
    jointMetric κ X B u v = jointMetric κ X B v u :=
  congrArg₂ (· + ·) (metric_symm κ X _ _) (H _ _)

theorem joint_add (κ : ℝ) (X : V) (H : ∀ a b c, B a (b+c) = B a b + B a c)
    (u v w : State) :
    jointMetric κ X B u (v+w) = jointMetric κ X B u v + jointMetric κ X B u w := by
  have E : core (v+w) = core v + core w := by simp [core]
  simp only [jointMetric,E,metric_add,Prod.snd_add,H]
  ring

theorem joint_smul (κ : ℝ) (X : V) (H : ∀ (r : ℝ) a b, B a (r • b) = r * B a b)
    (r : ℝ) (u v : State) :
    jointMetric κ X B u (r • v) = r * jointMetric κ X B u v := by
  have E : core (r • v) = r • core v := by simp [core]
  simp only [jointMetric,E,metric_smul,Prod.smul_snd,H,mul_add]

theorem joint_pos (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X)
    (Z : B 0 0 = 0) (u : State) (hu : u ≠ 0) (H : u.2.2 ≠ 0 → 0 < B u.2.2 u.2.2) :
    0 < jointMetric κ X B u u := by
  have M : metric κ X 0 0 = 0 := by
    simpa using metric_smul κ X 0 (0:State) (0:State)
  by_cases a : core u = 0
  · have F : u.2.2 ≠ 0 := fun h => hu ((show u = core u from Prod.ext rfl (Prod.ext rfl h)).trans a)
    simpa only [jointMetric,a,M,zero_add] using H F
  have P := metric_pos hk hq hn _ a
  by_cases c : u.2.2 = 0
  · simpa only [jointMetric,c,Z,add_zero] using P
  exact add_pos P (H c)

theorem joint_matrix (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X)
    (ξ : Spatial) {M : Matter → Matter} (H : ∀ a b, B (M a) b = B a (M b)) (u v : State) :
    jointMetric κ X B (jointMatrix κ X ξ M u) v =
    jointMetric κ X B u (jointMatrix κ X ξ M v) := by
  unfold jointMetric
  refine congrArg₂ (· + ·) ?_ (H _ _)
  simp only [metric,core,jointMatrix,energy,lift,lift_back hk hq hn,gSymbol_symm]
  simp [baseDot,dot,real_inner_smul_left,real_inner_smul_right]

#print axioms raw_symbol
#print axioms joint_pos
#print axioms joint_matrix
end EMKG.Full.Geometry.Charged.Jets.Hyper
