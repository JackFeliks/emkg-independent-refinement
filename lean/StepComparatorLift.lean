import StepComparatorRaw

/-! A mesh-dependent external smear may depend smoothly on the actual
configuration. Its derivatives in both orientations are smooth functions
of the original observations, with no derivative loss. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}

namespace Comparator
variable {n : ℕ} {t : ℝ} {a : Smear} {r l : Scalar} {c : Axis → Scalar}

abbrev Input := ℝ × SpaceTime × V
abbrev Point := ℝ × SpaceTime × Jet
abbrev Probe := ℝ × Input × V

structure Lift where
  eval : Input → GaugeSlots
  smooth : ContDiff ℝ ∞ eval
  even : ∀ r z X, eval (-r,z,X) = eval (r,z,X)
  pos : ∀ p, 0 < (eval p).1
  periodic : ∀ r X, FieldPeriodic (fun z => eval (r,z,X))

variable (d : Lift)

def labels (d : Lift) (r : ℝ) (n : ℕ) (t : ℝ) (y : Phase (Grid n)) : Array n :=
  fun x => d.eval (r,(t,location n x),y.1.1 x)

def newX (d : Lift) (p : Input) := packInitial (q p.2.2,d.eval p)

theorem newX_smooth : ContDiff ℝ ∞ (newX d) := by
  have E : ContDiff ℝ ∞ (fun p : Input => fun i j => q p.2.2 i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
      contDiff_iff_contDiffAt.mpr fun _ => cd_q (contDiff_snd.snd.contDiffAt) i j
  exact packInitial.contDiff.comp (E.prodMk d.smooth)

def line (d : Lift) (i : Axis) (p : Probe) :=
  newX d (p.2.1.1,p.2.1.2.1 + p.1 • direction i,p.2.1.2.2 + p.1 • p.2.2)

theorem line_smooth (i : Axis) : ContDiff ℝ ∞ (line d i) :=
  (newX_smooth d).comp (show ContDiff ℝ ∞ (fun p : Probe =>
    (p.2.1.1,p.2.1.2.1 + p.1 • direction i,p.2.1.2.2 + p.1 • p.2.2)) by fun_prop)

def dir (σ : Bool) (i : Axis) (j : Jet) :=
  j.2.1.2.2.1 i + (if σ then (1:ℝ) else -1) • j.2.1.2.2.2 i

def side (d : Lift) (σ : Bool) (i : Axis) (p : Point) :=
  signedQuotient (line d i) ((1:ℝ),0)
    (step p.2.2.1 σ,0,(p.1,p.2.1,p.2.2.2.1.1),dir σ i p.2.2)

theorem side_smooth (σ : Bool) (i : Axis) : ContDiff ℝ ∞ (side d σ i) := by
  have A : ContDiff ℝ ∞ (fun p : Point => step p.2.2.1 σ) := by
    cases σ <;> simp only [step,if_true,Bool.false_eq_true,if_false] <;> fun_prop
  have D : ContDiff ℝ ∞ (fun p : Point => dir σ i p.2.2) := by
    unfold dir
    fun_prop
  exact (signedQuotient_smooth (line_smooth d i) ((1:ℝ),0)).comp
    (A.prodMk (contDiff_const.prodMk
      ((contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.snd.fst.fst)).prodMk D)))

def transform (d : Lift) (p : Point) : Jet :=
  let j := p.2.2
  (j.1,(newX d (p.1,p.2.1,j.2.1.1),metricPart j.2.1.2.1,
     fun i => (2:ℝ)⁻¹ • (side d true i p + side d false i p),
     fun i => (2:ℝ)⁻¹ • (side d true i p - side d false i p)),j.2.2)

theorem transform_smooth : ContDiff ℝ ∞ (transform d) := by
  have X := (newX_smooth d).comp (show ContDiff ℝ ∞ (fun p : Point =>
    (p.1,p.2.1,p.2.2.2.1.1)) by fun_prop)
  have Z (σ : Bool) (i : Axis) := side_smooth d σ i
  exact contDiff_snd.snd.fst.prodMk ((X.prodMk
    ((metricPart.contDiff.comp contDiff_snd.snd.snd.fst.snd.fst).prodMk
    ((contDiff_pi.mpr fun i => (contDiff_const (c:=(2:ℝ)⁻¹)).smul
      ((Z true i).add (Z false i))).prodMk
     (contDiff_pi.mpr fun i => (contDiff_const (c:=(2:ℝ)⁻¹)).smul
      ((Z true i).sub (Z false i)))))).prodMk contDiff_snd.snd.snd.snd)

theorem transform_domain (p : Point) (D : Domain p.2.2) : Domain (transform d p) := by
  refine ⟨?_,d.pos _⟩
  let X := p.2.2.2.1.1
  let g := d.eval (p.1,p.2.1,X)
  change 0 < (q (packInitial (q X,g.1,g.2))).det
  rw [q_packInitial _ (q_symmetric _)]
  exact D.1

#print axioms transform_smooth
end Comparator
end EMKG.Full.Algebra
