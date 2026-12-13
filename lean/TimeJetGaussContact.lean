import TimeJetRateBase
import TimeJetSpace
import TimeJetContact

/-! Initial Gauss contact for a field with finite-order Hamiltonian
contact. The comparison needs the Gauss rate of the Hamilton vector
field to vanish, without a positive-time solution hypothesis. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Repair.Midpoint
open scoped ContDiff
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000

private def electricDerivs (v : SpaceTime → CanonicalPoint) (z : SpaceTime) (i : Axis) :=
  dx (fun w => (v w).2.2.1 i) i z

private theorem electricDerivs_smooth {v : SpaceTime → CanonicalPoint} (h : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (electricDerivs v) :=
  contDiff_pi.mpr fun i => smooth_dx (contDiff_pi.mp h.snd.snd.fst i) i

private theorem electricDerivs_contact {v w : SpaceTime → CanonicalPoint}
    (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) {n : ℕ} (h : Contact n v w) :
    Contact n (electricDerivs v) (electricDerivs w) := by
  refine contact_pi (electricDerivs_smooth hv) (electricDerivs_smooth hw) ?_
  intro i
  have E : ContDiff ℝ ∞ (fun p : CanonicalPoint => p.2.2.1 i) :=
    contDiff_pi.mp contDiff_id.snd.snd.fst i
  have H := h.comp hv hw (F:=fun p => p.2.2.1 i) (fun _ => E.contDiffAt) (fun _ => E.contDiffAt)
  exact H.spatial (contDiff_pi.mp hv.snd.snd.fst i) (contDiff_pi.mp hw.snd.snd.fst i) i

private def rateAt (e : ℝ) (p : Spatial × CanonicalPoint × CanonicalPoint) : ℝ :=
  (∑ i, p.1 i) + e * (charge p.2.2.2.2.2 p.2.1.2.1.2 + charge p.2.1.2.2.2 p.2.2.2.1.2)

private theorem rateAt_smooth (e : ℝ) : ContDiff ℝ ∞ (rateAt e) := by
  unfold rateAt charge
  apply ContDiff.add
  · exact ContDiff.sum fun i _ => contDiff_pi.mp contDiff_fst i
  · fun_prop

theorem rate_contact (e : ℝ) {u v w : SpaceTime → CanonicalPoint}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    {n : ℕ} (h : Contact n v w) :
    Contact n (rate e u v) (rate e u w) := by
  have r : Contact n u u := fun _ _ _ => rfl
  have A := electricDerivs_smooth hv
  have B := electricDerivs_smooth hw
  have P := (electricDerivs_contact hv hw h).pair (r.pair h hu hu hv hw)
    A B (hu.prodMk hv) (hu.prodMk hw)
  exact P.comp (A.prodMk (hu.prodMk hv)) (B.prodMk (hu.prodMk hw)) (F:=rateAt e)
    (fun _ => (rateAt_smooth e).contDiffAt) (fun _ => (rateAt_smooth e).contDiffAt)

theorem gauss_smooth (e : ℝ) {b : Fields} (h : RegularFields b) :
    ContDiff ℝ ∞ (continuumGauss e b) := by
  unfold continuumGauss charge
  exact (ContDiff.sum fun i _ => smooth_dx (h.E i) i).add
    (contDiff_const.mul ((h.p.snd.mul h.φ.fst).sub (h.p.fst.mul h.φ.snd)))

theorem dt_gauss (e : ℝ) {b : Fields} (hb : RegularFields b) :
    dt (continuumGauss e b) = rate e (fieldValue b) (dt (fieldValue b)) := by
  rw [dt_field hb]
  funext z
  obtain ⟨t,x⟩ := z
  have H : HasDerivAt (fun s : ℝ => (s,x)) timeAxis t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
  have L := ((gauss_smooth e hb).differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t H
  exact L.unique (continuumGauss_deriv e b hb t x)

theorem gauss_contact (κ e μ : ℝ) {b : Fields} (hb : RegularFields b) {n : ℕ}
    (h : Contact n (dt (fieldValue b)) (flow κ e μ b))
    (r : rate e (fieldValue b) (flow κ e μ b) = 0)
    (h0 : ∀ x : Spatial, continuumGauss e b (0,x) = 0) :
    Contact (n+1) (continuumGauss e b) 0 := by
  apply Contact.extend _ h0
  have zero : dt (0 : SpaceTime → ℝ) = 0 := by funext z; simp [dt]
  rw [dt_gauss e hb,zero,← r]
  exact rate_contact e (field_smooth hb) (smooth_dt (field_smooth hb)) (flow_smooth κ e μ hb) h

#print axioms gauss_contact
end EMKG.Full.Geometry.Charged.Jets
