import BracketContinuum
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

theorem Along.evaluate (p : Along κ e μ τ f u) (a d : Smear) (ht : t ∈ Icc 0 τ) :
    formal κ e μ f a d t =
      normalR κ e f a.lapse d.lapse t - mixedR κ e μ f d.shift a.lapse t +
      (mixedR κ e μ f a.shift d.lapse t + spatialR κ e f a.shift d.shift t) := by
  unfold formal recast normalR mixedR spatialR
  rw [frame_pair p.hk e μ p.hf p.hp a.good a.space d.good d.space a.pos d.pos t (p.gauss t ht),
    sum_add_distrib]

@[simp] theorem mixedR_zero (κ e μ : ℝ) (f : Fields) (s : Scalar) (t : ℝ) :
    mixedR κ e μ f (fun _ _ => 0) s t = 0 := by simp [mixedR,spatialIntegral]

theorem dx0 (i : Axis) (z : SpaceTime) : dx (fun _ => (0:ℝ)) i z = 0 := by
  simp [Jets.dx,spatialD]

@[simp] theorem spatialR_zero (κ e : ℝ) (f : Fields) (b : Axis → Scalar) (t : ℝ) :
    spatialR κ e f b (fun _ _ => 0) t = 0 := by simp [spatialR,spatialIntegral,dx0]

@[simp] theorem zero_spatialR (κ e : ℝ) (f : Fields) (b : Axis → Scalar) (t : ℝ) :
    spatialR κ e f (fun _ _ => 0) b t = 0 := by simp [spatialR,spatialIntegral,dx0]

theorem Along.normal_eval (p : Along κ e μ τ f u) (a d : Smear) (A : a.shift = fun _ _ => 0)
    (D : d.shift = fun _ _ => 0) (ht : t ∈ Icc 0 τ) :
    formal κ e μ f a d t = normalR κ e f a.lapse d.lapse t := by
  rw [p.evaluate a d ht,A,D]
  simp

theorem Along.HH (p : Along κ e μ τ f u) (S : Test s) (R : Test r) :
    Pairs τ u (hhGen κ e μ S) (hhGen κ e μ R) (normalR κ e f s r) := by
  refine (p.both (up S) (down S) (up R) (down R)).congr (Eventually.of_forall fun _ _ _ => rfl) ?_
  intro t ht
  rw [p.normal_eval _ _ rfl rfl ht,p.normal_eval _ _ rfl rfl ht,
    p.normal_eval _ _ rfl rfl ht,p.normal_eval _ _ rfl rfl ht,sub_sub_sub_comm,
    split_normal p S (up R).good,split_normal p S (down R).good,normal_flip κ e f s _,
    normal_flip κ e f s (down R).lapse,normal_flip κ e f s r,← split_normal p R S]
  ring

theorem Along.mixed_eval (p : Along κ e μ τ f u) (B : ∀ i, Test (b i)) (a : Smear)
    (D : a.shift = fun _ _ => 0) (ht : t ∈ Icc 0 τ) :
    formal κ e μ f (spatial B) a t - formal κ e μ f unitFrame a t = mixedR κ e μ f b a.lapse t := by
  rw [p.evaluate _ _ ht,p.evaluate _ _ ht,D]
  change _ - (normalR κ e f (spatial B).lapse a.lapse t -
    mixedR κ e μ f (fun _ _ => 0) (spatial B).lapse t +
      (mixedR κ e μ f (fun _ _ => 0) a.lapse t +
        spatialR κ e f (fun _ _ => 0) (fun _ _ => 0) t)) = mixedR κ e μ f (spatial B).shift a.lapse t
  simp

theorem Along.DH (p : Along κ e μ τ f u) (B : ∀ i, Test (b i)) (S : Test s) :
    Pairs τ u (ddGen κ e μ B) (hhGen κ e μ S) (mixedR κ e μ f b s) := by
  refine (p.both (spatial B) unitFrame (up S) (down S)).congr ?_ ?_
  · filter_upwards [p.grid,p.goodC B,p.goodH S] with n Z U V
    intro t ht
    exact PreQ.DH (Z t ht) (U t ht).diff ((link_smooth e b n t).differentiable (by simp) _)
      (V t ht).2
  · intro t ht
    rw [sub_sub_sub_comm,p.mixed_eval B _ rfl ht,p.mixed_eval B _ rfl ht,split_mixed p B S]

theorem Along.DD (p : Along κ e μ τ f u) (B : ∀ i, Test (b i)) (D : ∀ i, Test (c i)) :
    Pairs τ u (ddGen κ e μ B) (ddGen κ e μ D) (spatialR κ e f b c) := by
  refine (p.both (spatial B) unitFrame (spatial D) unitFrame).congr ?_ ?_
  · filter_upwards [p.grid,p.goodC B,p.goodC D] with n Z U V
    intro t ht
    exact PreQ.DD (Z t ht) (U t ht).diff ((link_smooth e b n t).differentiable (by simp) _)
      (V t ht).diff ((link_smooth e c n t).differentiable (by simp) _) (U t ht).2 (V t ht).2
  · intro t ht
    simp only [fun a d => p.evaluate a d ht,spatial,unitFrame,useFrame,Smearing.unit,
      spatialR_zero,zero_spatialR]
    ring

theorem Along.DG_exact (p : Along κ e μ τ f u) (B : ∀ i, Test (b i)) (l : Scalar) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      poisson raiseOmega (ddGen κ e μ B n t) (ggGen e l n t) (u n t) = 0 ∧
        gaugeR e f b l t = 0 := by
  filter_upwards [p.grid,p.goodC B] with n Z U
  intro t ht
  refine ⟨PreQ.DG (Z t ht) (U t ht).diff ((link_smooth e b n t).differentiable (by simp) _)
    (U t ht).2 _,?_⟩
  simp [gaugeR,spatialIntegral,p.gauss t ht]

theorem Along.DG (p : Along κ e μ τ f u) (B : ∀ i, Test (b i)) (l : Scalar) :
    Pairs τ u (ddGen κ e μ B) (ggGen e l) (gaugeR e f b l) := by
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [p.DG_exact B l] with n W
  intro t ht
  rw [(W t ht).1,(W t ht).2]
  simp
#print axioms Along.HH
#print axioms Along.DH
#print axioms Along.DD
#print axioms Along.DG
end EMKG.Full.Algebra
