import HyperSymmetry
import TimeJetProlongExact

/-! Identify the symbol in the canonical prolongation itself. The
complementary terms are the principal curls and Gauss divergence. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


def principalInput (d : Axis → Fast) (i : Axis) : Prolonged := (0,put (d i))

def canonical (κ e μ : ℝ) (s : Prolonged) (d : Axis → Fast) : State :=
  observe e (prolong_linear κ e μ s (principalInput d)).2

theorem canonical_action (κ e μ : ℝ) {l : Base}
    (hd : 0 < (q l.1).det) (hn : 0 < N l.1) (u : Fast)
    (b : CanonicalPoint) (d : Axis → Fast) :
    canonical κ e μ (b,embed e l u) d = (0, spatial (fun i => action κ l.1 (d i))) := by
  let g (i) := fderiv ℝ (jetFlux κ e μ) (embed e l u) (put (d i))
  have A : (fun i => takeFast (g i)) = fun i => action κ l.1 (d i) :=
    funext fun _ => flux_high_derivative κ e μ hd hn _ _
  rw [← A]
  change observe e (prolongAssemble (0,g)).2 = _
  have Z (i) : connection e (0,0,0) i = 0 := by simp [connection]
  simp only [observe,prolongAssemble,packExtended,assemble,configFlux,low,takeG,
    Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,zero_sub,neg_neg,Z,add_zero]
  rfl

theorem canonical_actual (κ e μ : ℝ) {f : Fields} (hf : RegularFields f)
    (z : SpaceTime) (d : Axis → Fast) :
    canonical κ e μ (prolong f z) d =
      (0, spatial (fun i => action κ (f.X z) (d i))) := by
  have E := canonical_action κ e μ (l:=(observe e (fieldJet f z)).1) (hf.det z) (hf.lapse z)
    (observe e (fieldJet f z)).2 (fieldValue f z) d
  rw [embed_actual] at E
  exact E

structure Compatible (ξ : Spatial) (v : State) : Prop where
  gravity : ∀ i j, ξ i • v.2.1.2 j = ξ j • v.2.1.2 i
  matter : CompatibleM ξ v.2.2

theorem canonical_symbol (hk : κ ≠ 0) (e μ : ℝ) {l : Base}
    (hq : (q l.1).PosDef) (hn : 0 < N l.1) (u : Fast) (b : CanonicalPoint)
    {ξ : Spatial} {v : State} (h : Compatible ξ v) :
    canonical κ e μ (b,embed e l u) (fun i => ξ i • v.2) = matrix κ l.1 ξ v := by
  rw [canonical_action κ e μ hq.det_pos hn]
  refine Prod.ext rfl ((lift_bijective hk hq hn).1 ?_)
  have R (w : Fast) : lift κ l.1 (back κ l.1 w) = w :=
    Prod.ext (lift_back hk hq hn w.1) rfl
  change lift κ l.1 (spatial _) = lift _ _ (back _ _ _)
  rw [R,← principal_rank]
  refine Prod.ext ?_ ?_
  · have H := gravity_reduce hk hq hn (fun i => ξ i • v.2.1) h.gravity
    have L (i) : liftG κ l.1 (ξ i • v.2.1) = ξ i • liftG κ l.1 v.2.1 :=
      congrArg Prod.fst (lift_smul κ l.1 (ξ i) v.2)
    simp only [L] at H
    exact H
  · change mRate (fun i => mAction l.1 (ξ i • v.2.2)) =
      mDiff l.1 (fun i => ξ i • v.2.2)
    have H := congrArg Prod.snd (principal_rank l.1 ξ (lift κ l.1 v.2))
    refine Eq.trans ?_ H.symm
    rw [show (symbol l.1 ξ (lift κ l.1 v.2)).2 = mSymbol l.1 ξ v.2.2 from rfl,
      ← mSymbol_eq l.1 h.matter]
    simp only [mAction_smul,mRate,mScatter,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
      smul_eq_mul,mul_sub]

theorem symmetric_extension (hk : κ ≠ 0) (e μ : ℝ) {l : Base}
    (hq : (q l.1).PosDef) (hn : 0 < N l.1) (u : Fast) (b : CanonicalPoint) :
    (∀ v, v ≠ 0 → 0 < metric κ l.1 v v) ∧
    (∀ ξ v w, metric κ l.1 (matrix κ l.1 ξ v) w = metric κ l.1 v (matrix κ l.1 ξ w)) ∧
    (∀ ξ v, Compatible ξ v →
      canonical κ e μ (b,embed e l u) (fun i => ξ i • v.2) = matrix κ l.1 ξ v) :=
  ⟨metric_pos hk hq hn,metric_matrix hk hq hn,fun _ _ h => canonical_symbol hk e μ hq hn u b h⟩

#print axioms symmetric_extension
#print axioms canonical_actual
end EMKG.Full.Geometry.Charged.Jets.Hyper
