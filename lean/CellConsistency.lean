import CellFamily
import SmallRaw
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open scoped ContDiff
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

open Set
open Physical (V)
open GravityEquation (state rebuild)
variable {f : Fields} {T : ℝ}

structure SmallSlices (s : ℕ) (T C : ℝ) (f : Fields) (center : V) (R : ℝ) : Prop where
  flat : q center = 1
  unit : N center = 1
  nonneg : 0 ≤ R
  tiny : gain C s * (6*tripleR (gain C s) R) < 1/2
  size : ∀ t ∈ Icc 0 T, Cap s (gravitySpectrum center (fun x => state f (t,x))) R

theorem pair_rhs (b : Module.Basis α ℝ State) (hs : 4 ≤ s)
    (hf : RegularFields f) (pf : PeriodicFields f) (κ e m : ℝ)
    (mom : Moment C) (hc : 0 ≤ C) {center : V} {R : ℝ}
    (small : SmallSlices s T C f center R)
    (both : ∀ c : Cell T, Cap s (gravitySpectrum center (poly b s (c.z b s f))) R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : Cell T,
      ‖flow b κ e m s (c.z b s f) -
        projectReal b c.n (fun d => taper c.n d * wt s d)
          (spatialRhs κ e m (fun x => state f (c.mid,x)))‖ ≤ B*c.cost := by
  let w := pairState (T:=T) b s f
  have h := pair_control b s T f hf pf hs
  have lo : Variation.VC s pairGap w := lower_vc h
  have sz (x : Cell T × Bool) : Cap s (gravitySpectrum center (w x)) R := by
    rcases x with ⟨c,_|_⟩
    · exact small.size c.mid c.center
    · exact both c
  obtain ⟨_,⟨raw⟩⟩ := small_raw lo hs mom hc center small.flat small.unit
    small.nonneg small.tiny sz
  have v := jet_of_vector (lo.map rebuild.toLinearMap)
  have chart : Variation.Chart s pairGap (fun t x => rebuild (w t x)) :=
    from_raw raw v.momentum v.gradient v.matter
  have dw (t : Cell T × Bool) : Differentiable ℝ (w t) := by
    rcases t with ⟨c,_|_⟩
    · exact (slice_smooth f hf c.mid).differentiable (by simp)
    · exact (poly_smooth b s (c.z b s f)).differentiable (by simp)
  obtain ⟨B,hB,g⟩ := rhs_uniform b κ e m chart (controlled_derivative hs h dw)
  refine ⟨B,hB,fun c => ?_⟩
  have hz : c.z b s f ∈ derivativeSpace b c.n :=
    (derivativeSpace b c.n).smul_mem _ ((derivativeSpace b c.n).add_mem
      (projected_mem b s c.n f hf pf c.t) (projected_mem b s c.n f hf pf (c.t+c.k)))
  rw [flow_project b κ e m s hz (chart.pos (c,true)) (chart.lapse (c,true))]
  have e₀ := g (c,true) (c,false) c.n
  rw [show pairGap (c,true) (c,false) = c.cost by simp [pairGap]] at e₀
  exact e₀

theorem cell_defects (b : Module.Basis α ℝ State) (hs : 4 ≤ s)
    (hf : RegularFields f) (pf : PeriodicFields f) (κ e m : ℝ)
    (mom : Moment C) (hc : 0 ≤ C) {center : V} {R : ℝ}
    (small : SmallSlices s T C f center R)
    (both : ∀ c : Cell T, Cap s (gravitySpectrum center (poly b s (c.z b s f))) R)
    (hκ : κ ≠ 0) (law : ContinuumLaw κ e m T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ c : Cell T, (c.n:ℝ)⁻¹ ≤ c.k^2 →
      let y := projectedPath b s c.n f
      ‖flow b κ e m s (c.z b s f) - c.k⁻¹ • (y (c.t+c.k)-y c.t)‖ ≤ L*c.k^2 := by
  obtain ⟨B,hB,g⟩ := pair_rhs b hs hf pf κ e m mom hc small both
  obtain ⟨a,ha,bd⟩ := projectedPath_third_bound b s T f hf pf
  have lo := lower_vc (pair_control b s T f hf pf hs)
  have sz (x : Cell T × Bool) : Cap s (gravitySpectrum center (pairState b s f x)) R := by
    rcases x with ⟨c,_|_⟩
    · exact small.size c.mid c.center
    · exact both c
  obtain ⟨_,⟨raw⟩⟩ := small_raw lo hs mom hc center small.flat small.unit
    small.nonneg small.tiny sz
  refine ⟨2*B+a,by positivity,?_⟩
  intro c cut
  let y := projectedPath b s c.n f
  have reg : ContDiff ℝ ∞ y := projectedPath_smooth b _ _ f hf
  have vel : ContDiff ℝ 2 (deriv y) := ContDiff.deriv' (reg.of_le (by norm_cast))
  have sub : Icc c.t (c.t+c.k) ⊆ Icc 0 T := Icc_subset_Icc c.ht c.hT
  have pos (x : Spatial) : (q (f.X (c.mid,x))).PosDef := by
    have hh := raw.positive_metric (c,false) x
    change (q (rebuild (state f (c.mid,x))).1.1).PosDef at hh
    rw [GravityEquation.rebuild_state] at hh
    exact hh
  have est : ‖flow b κ e m s (c.z b s f) - deriv y c.mid‖ ≤ 2*B*c.k^2 := by
    rw [projectedPath_rate b κ e m T s c.n f hf law _ c.center hκ pos]
    refine (g c).trans ?_
    unfold Cell.cost
    nlinarith only [mul_le_mul_of_nonneg_left cut hB]
  exact step_defect (t:=c.t) (y:=y) (v:=deriv y) c.hk ha
    (fun u _ => (reg.differentiable (by simp) u).hasDerivAt)
    (fun u hu => ⟨vel.contDiffAt,bd c.n u (sub hu)⟩) est

#print axioms pair_rhs
#print axioms cell_defects
end Family
end EMKG.Uniform.Torus
