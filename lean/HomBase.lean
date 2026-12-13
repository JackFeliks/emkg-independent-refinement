import ConstRef
import ExactSum
import FastSpeedGrad

/-! Spatially constant updates transport between lattices at the same
mesh parameter. The charged scalar readout still depends on that parameter.
Vanishing adjoint differences remove all inverse mesh factors from scatter. -/
noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative Geometry Geometry.Charged Algebra Length
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts step edge rawCurl)
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {G : Type} [Fintype G]

def uniformJet (a : CanonicalPoint) : Jet :=
  J (moves 0) 1 0 (fromSites (fun _ => a))

theorem hom_J (T : Shifts G) (h : ℝ) (i : G) (a : CanonicalPoint) :
    J T h i (fromSites (fun _ => a)) = uniformJet a := by
  have E : a.1.1 + a.1.1 - (2:ℝ) • a.1.1 = 0 := by module
  change ((0:ℝ),observeG T h i (fromSites (fun _ : G => a)).1,
    MatterLift.extract T h i (fromSites (fun _ : G => a)).2) =
    ((0:ℝ),observeG (moves 0) 1 0 (fromSites (fun _ : Grid 0 => a)).1,
    MatterLift.extract (moves 0) 1 0 (fromSites (fun _ : Grid 0 => a)).2)
  simp [observeG,fromSites,MatterLift.extract,MatterLift.signed,edge,rawCurl,E]

theorem hom_single (x : Phase (Grid 0)) :
    fromSites (fun _ : Grid 0 => site x 0) = x := by
  rw [← from_site x]
  apply congrArg fromSites
  funext i
  have hc : Fintype.card (Grid 0) = 1 := by
    change Fintype.card (Fin 3 → ZMod (0+1)) = _
    rw [Fintype.card_fun,ZMod.card]
    rfl
  obtain ⟨z,eq⟩ := Fintype.card_eq_one_iff.mp hc
  exact congrArg (site x) ((eq 0).trans (eq i).symm)

theorem hom_inside (n : ℕ) (h : ℝ) (U : Region) (x : Phase (Grid 0))
    (hx : Inside (moves 0) h U x) :
    Inside (moves n) h U (fromSites (fun _ => site x 0)) := by
  intro i
  have a := hx 0
  rw [← hom_single x,slots,hom_J] at a
  rw [slots,hom_J]
  exact a

def collapse (g : OJet) : CanonicalPoint :=
  ((g.1.2.1,-g.1.1),(g.2.2.1.2,g.2.1.2),
    (fun j => -(g.2.2.1.1 j), -(g.2.1.1 + ∑ i, g.2.2.2.1.1 i)))

omit [Fintype G] in
theorem hom_scatter (T : Shifts G) (h : ℝ) (σ : Bool) (g : OJet) (i : G) :
    scatter T h σ (fun _ => g) i = collapse g := by
  have eq (w : Physical.V) : w + w - (2:ℝ) • w = 0 := by module
  simp [scatter,adjDiff,eq,collapse]

def uniformGrad (h κ e μ : ℝ) (σ : Bool) (a : CanonicalPoint) : OJet :=
  oGrad κ e μ (step h σ) (identify (zeroJet a))

def uniformSpeed (h κ e μ : ℝ) (a : CanonicalPoint) : CanonicalPoint :=
  mid (collapse (uniformGrad h κ e μ true a)) (collapse (uniformGrad h κ e μ false a))

omit [Fintype G] in
theorem hom_grad (T : Shifts G) (h κ e μ : ℝ) (σ : Bool) (a : CanonicalPoint) :
    siteGrad T h κ e μ σ (fromSites (fun _ => a)) = fun _ => uniformGrad h κ e μ σ a := by
  funext i
  simp only [siteGrad,ExactTest.obs_constant,uniformGrad]

theorem hom_velocity (T : Shifts G) (h κ e μ : ℝ) (U : Region) (a : CanonicalPoint)
    (v : Phase G) (hh : h ≠ 0) (he : e ≠ 0)
    (hx : Inside T h U (fromSites (fun _ => a)))
    (ha : Canonical (H T h κ e μ) omega (fromSites (fun _ => a)) v) :
    v = fromSites (fun _ => uniformSpeed h κ e μ a) := by
  rw [canonical_scatter _ _ _ _ _ U _ _ hh he hx ha]
  have s (σ : Bool) : siteScatter T h κ e μ σ (fromSites (fun _ => a)) =
      fun _ => collapse (uniformGrad h κ e μ σ a) := by
    funext j
    rw [siteScatter,hom_grad,hom_scatter]
  rw [s,s]
  unfold uniformSpeed mid
  rw [one_div]
  rfl

theorem hom_canonical (T : Shifts G) (h κ e μ : ℝ) (U : Region) (a : CanonicalPoint)
    (hh : h ≠ 0) (he : e ≠ 0) (hx : Inside T h U (fromSites (fun _ => a))) :
    Canonical (H T h κ e μ) omega (fromSites (fun _ => a))
      (fromSites (fun _ => uniformSpeed h κ e μ a)) := by
  have d := PreQ.grid_smooth (n:=2) hh he κ μ (fun i => U.hs _ (hx i))
  have c := PreQ.canonical_grid (d.differentiableAt (by norm_num))
  rwa [hom_velocity T h κ e μ U a _ hh he hx c] at c

#print axioms hom_J
#print axioms hom_single
#print axioms hom_inside
#print axioms hom_scatter
#print axioms hom_grad
#print axioms hom_velocity
#print axioms hom_canonical
end EMKG.Full.Selector
