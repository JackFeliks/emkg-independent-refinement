import BracketSigned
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

structure Along (κ e μ τ : ℝ) (f : Fields) (u : ∀ n : ℕ, ℝ → Phase (Grid n)) : Prop where
  hk : κ ≠ 0
  he : e ≠ 0
  hf : RegularFields f
  hp : PeriodicFields f
  close : ∃ C, 0 ≤ C ∧ Close f τ C u
  gauss : ∀ t ∈ Icc 0 τ, ∀ x, continuumGauss e f (t,x) = 0
  grid : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x, gaussSite (moves n) (spacing n) e x (u n t) = 0

theorem Along.good (p : Along κ e μ τ f u) (a : Smear) :
    Regular e τ u (phys κ e μ a) := by
  obtain ⟨_,hC,U⟩ := p.close
  obtain ⟨_,_,_,_,E⟩ := ready κ μ p.he a p.hf p.hp hC U
  filter_upwards [E] with n H
  exact fun t ht => (H t ht).1

theorem Along.goodH (p : Along κ e μ τ f u) (S : Test s) :
    Regular e τ u (hhGen κ e μ S) := (p.good _).sub (p.good _)

theorem Along.goodC (p : Along κ e μ τ f u) (B : ∀ i, Test (b i)) :
    Regular e τ u (ccGen κ e μ B) := (p.good _).sub (p.good _)

theorem Along.pairs (p : Along κ e μ τ f u) (a d : Smear) :
    Pairs τ u (phys κ e μ a) (phys κ e μ d) (formal κ e μ f a d) := by
  obtain ⟨_,hC,U⟩ := p.close
  exact formal_rate κ μ p.he a d p.hf p.hp hC U

theorem Along.both (p : Along κ e μ τ f u) (a b c d : Smear) :
    Pairs τ u (fun n t z => phys κ e μ a n t z - phys κ e μ b n t z)
      (fun n t z => phys κ e μ c n t z - phys κ e μ d n t z)
      (fun t => (formal κ e μ f a c t - formal κ e μ f a d t) -
        (formal κ e μ f b c t - formal κ e μ f b d t)) :=
  ((p.pairs a c).right (p.pairs a d) (p.good c) (p.good d)).left
    ((p.pairs b c).right (p.pairs b d) (p.good c) (p.good d)) (p.good a) (p.good b)

#print axioms Along.both
end EMKG.Full.Algebra
