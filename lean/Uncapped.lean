import Boundary

/-! Separate the two physical inputs from the numerical branch.
Compare refers only to the reference. SplitLaw concerns arbitrary
admissible single steps, including shorter artificial ones. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {G : Type} [Fintype G]

def Update (T : Shifts G) (h κ e μ k : ℝ) (x y : Phase G) : Prop :=
  ∃ a : Phase G, y-x = k • a ∧ Canonical (H T h κ e μ) omega (mid y x) a

def Compare (T : Shifts G) (h κ e μ L k M : ℝ) (u v : Phase G) : Prop :=
  ∃ d b : Phase G, v-u = k • d ∧ Canonical (H T h κ e μ) omega (mid v u) b ∧
    ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => mid v u) 0) L ∧
    (∀ i, ‖J T h i d‖ ≤ L) ∧ defectSq T h (d-b) ≤ M

def SplitLaw (U : Region) (κ e μ L : ℝ) : Prop :=
  ∀ K W : ℝ, 0 ≤ K → 0 ≤ W →
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
    ∀ {I : Type} [Fintype I] (T : Shifts I) (h k : ℝ) (x y u v d : Phase I),
      |h| ≤ 1 → h ≠ 0 → 0 ≤ k → Commuting T →
      Inside T h U x → Inside T h U y → Inside T h U u → Inside T h U v →
      Update T h κ e μ k x y → v-u = k • d → (∀ i, ‖J T h i d‖ ≤ L) →
      ∀ i, Split (localEnergy κ e μ K W) h k A C (jetPair T h x u i) (jetPair T h y v i)

theorem no_escape (U : Region) (κ e μ L : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (law : SplitLaw U κ e μ L) :
    ∃ η δ Z : ℝ, 0 < η ∧ 0 < δ ∧ 0 < Z ∧
    ∀ {I : Type} [Fintype I] (T : Shifts I) (h k M r : ℝ) (x y u v : Phase I),
      |h| ≤ η → h ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T →
      Inside T h U x → Inside T h U y → Inside T h U u → Inside T h U v →
      Update T h κ e μ k x y → Compare T h κ e μ L k M u v →
      Z*(defectSq T h (x-u)+M) < r^2 → defectSq T h ((y-v)-(x-u)) < r^2 := by
  obtain ⟨η,K,W,hη,hK,hW,elim⟩ := boundary_exclusion U κ e μ L hκ hp ht
  obtain ⟨A,C,hA,hC,split⟩ := law K W hK hW
  obtain ⟨δ,Z,hδ,hZ,est⟩ := elim A C hA hC
  refine ⟨min η 1,δ,Z,lt_min hη zero_lt_one,hδ,hZ,?_⟩
  intro I _ T h k M r x y u v sh hh hk sk comm hx hy hu hv upd cmp small
  obtain ⟨d,b,dv,hb,ref,fd,res⟩ := cmp
  have sp := split T h k x y u v d (le_trans sh (min_le_right _ _)) hh hk comm
    hx hy hu hv upd dv fd
  obtain ⟨a,dy,ha⟩ := upd
  exact est T h k M r x y u v a b d (le_trans sh (min_le_left _ _)) hh he hk sk comm
    hx hy hu hv dy dv ha hb ref fd res sp small

theorem uncapped (U : Region) (κ e μ L : ℝ) (hκ : κ ≠ 0) (he : e ≠ 0)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (law : SplitLaw U κ e μ L) :
    ∃ η c B K W D : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ D ∧
    (∀ {I : Type} [Fintype I] (T : Shifts I) (h : ℝ) (x u : Phase I),
      |h| ≤ η → Inside T h U x → Inside T h U u →
      c * defectSq T h (x-u) ≤ val T h κ e μ K W x u ∧
      val T h κ e μ K W x u ≤ B * defectSq T h (x-u)) ∧
    ∀ {I : Type} [Fintype I] (T : Shifts I) (h k M : ℝ) (x y u v : Phase I),
      |h| ≤ η → h ≠ 0 → 0 ≤ k → Commuting T →
      Inside T h U x → Inside T h U y → Inside T h U u → Inside T h U v →
      Update T h κ e μ k x y → Compare T h κ e μ L k M u v →
      val T h κ e μ K W y v - val T h κ e μ K W x u ≤
        k*D*(defectSq T h (x-u)+defectSq T h (y-v)+M) := by
  obtain ⟨η,c,B,K,W,hη,hc,hB,hK,hW,eqv,get⟩ := positive_split U κ e μ L hκ hp ht
  obtain ⟨A,C,hA,hC,split⟩ := law K W hK hW
  obtain ⟨D,hD,est⟩ := get A C hA hC
  refine ⟨min η 1,c,B,K,W,D,lt_min hη zero_lt_one,hc,hB,hD,?_,?_⟩
  · intro I _ T h x u sh
    exact eqv T h x u (le_trans sh (min_le_left _ _))
  intro I _ T h k M x y u v sh hh hk comm hx hy hu hv upd cmp
  obtain ⟨d,b,dv,hb,ref,fd,res⟩ := cmp
  have sp := split T h k x y u v d (le_trans sh (min_le_right _ _)) hh hk comm
    hx hy hu hv upd dv fd
  obtain ⟨a,dy,ha⟩ := upd
  exact est T h k M x y u v a b d hh he hk comm hx hy hu hv dy dv ha hb ref fd res sp

#print axioms no_escape
#print axioms uncapped
end EMKG.Full.PositiveStep
