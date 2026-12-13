import TimeJetContact
import TimeJetSpace

/-! The full Hamiltonian spatial operator preserves each order of initial
time contact. Neither homogeneity nor a constraint identity is needed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical Set
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000

variable {b c : Fields} {n : ℕ}

def packJet (p : CanonicalPoint × (Axis → CanonicalPoint)) : OJet :=
  ((p.1.1.1,p.1.1.2,fun i => (p.2 i).1.1,0),(p.1.2.1.2,p.1.2.2.2),
    (p.1.2.1.1,p.1.2.2.1),(0,fun i => (p.2 i).2.1.2),
    fun i j => (p.2 i).2.1.1 j - (p.2 j).2.1.1 i)

theorem pack_smooth : ContDiff ℝ ∞ packJet := by
  unfold packJet
  fun_prop

theorem packed (hb : RegularFields b) :
    (fun z => packJet (fieldValue b z,spatialD (fieldValue b) z)) = fieldJet b := by
  funext z
  have H (i : Axis) : spatialD (fieldValue b) z i =
      ((spatialD b.X z i,spatialD b.P z i),
       (fun j => spatialD (b.A j) z i,spatialD b.φ z i),
       (fun j => spatialD (b.E j) z i,spatialD b.p z i)) := by
    apply (Gowdy.line_derivative (field_smooth hb) z (direction i)).unique
    exact ((Gowdy.line_derivative hb.X z (direction i)).prodMk
      (Gowdy.line_derivative hb.P z (direction i))).prodMk
      (((hasDerivAt_pi.mpr fun j => Gowdy.line_derivative (hb.A j) z (direction i)).prodMk
        (Gowdy.line_derivative hb.φ z (direction i))).prodMk
        ((hasDerivAt_pi.mpr fun j => Gowdy.line_derivative (hb.E j) z (direction i)).prodMk
        (Gowdy.line_derivative hb.p z (direction i))))
  simp only [packJet,H,fieldValue,fieldJet]

theorem jet_smooth (hb : RegularFields b) : ContDiff ℝ ∞ (fieldJet b) := by
  rw [← packed hb]
  exact pack_smooth.comp ((field_smooth hb).prodMk (smooth_spatial (field_smooth hb)))

theorem Contact.jet (h : Contact n (fieldValue b) (fieldValue c))
    (hb : RegularFields b) (hc : RegularFields c) : Contact n (fieldJet b) (fieldJet c) := by
  have B := field_smooth hb
  have C' := field_smooth hc
  have J := h.pair (h.gradient B C') B C' (smooth_spatial B) (smooth_spatial C')
  rw [← packed hb,← packed hc]
  exact J.comp (B.prodMk (smooth_spatial B)) (C'.prodMk (smooth_spatial C'))
    (F:=packJet) (fun _ => pack_smooth.contDiffAt) (fun _ => pack_smooth.contDiffAt)

theorem Contact.flux (h : Contact n (fieldValue b) (fieldValue c)) (κ e μ : ℝ)
    (hb : RegularFields b) (hc : RegularFields c) :
    Contact n (continuumFlux κ e μ b) (continuumFlux κ e μ c) := by
  apply (h.jet hb hc).comp (jet_smooth hb) (jet_smooth hc)
    (F:=fun j => represent (fderiv ℝ (continuumDensity κ e μ) j))
  · intro z
    exact represent_smooth.contDiffAt.comp _
      ((continuumDensity_smooth κ e μ b hb z).fderiv_right (m:=∞) (by simp))
  · intro z
    exact represent_smooth.contDiffAt.comp _
      ((continuumDensity_smooth κ e μ c hc z).fderiv_right (m:=∞) (by simp))

def assemble (p : OJet × (Axis → OJet)) : CanonicalPoint :=
  ((p.1.1.2.1,-(p.1.1.1 - ∑ i, (p.2 i).1.2.2.1 i)),
   (p.1.2.2.1.2,p.1.2.1.2),
   (fun j => -(p.1.2.2.1.1 j - ∑ i, ((p.2 i).2.2.2.2 i j - (p.2 i).2.2.2.2 j i)),
    -(p.1.2.1.1 - ∑ i, (p.2 i).2.2.2.1.2 i)))

theorem assemble_smooth : ContDiff ℝ ∞ assemble := by
  unfold assemble
  fun_prop

theorem Contact.hamiltonian (h : Contact n (fieldValue b) (fieldValue c)) (κ e μ : ℝ)
    (hb : RegularFields b) (hc : RegularFields c) :
    Contact n (flow κ e μ b) (flow κ e μ c) := by
  have H := h.flux κ e μ hb hc
  have B := continuumFlux_smooth κ e μ b hb
  have G := continuumFlux_smooth κ e μ c hc
  have P := H.pair (H.gradient B G) B G (smooth_spatial B) (smooth_spatial G)
  exact P.comp (B.prodMk (smooth_spatial B)) (G.prodMk (smooth_spatial G))
    (F:=assemble) (fun _ => assemble_smooth.contDiffAt) (fun _ => assemble_smooth.contDiffAt)

#print axioms Contact.hamiltonian
end EMKG.Full.Geometry.Charged.Jets
