import GravityEquationImage

/-! A zeroth Fourier mode obstruction to forgetting the auxiliary
gradient before evaluating the nonlinear Hamiltonian. -/
noncomputable section
namespace EMKG.Full.GravityEquation
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open MatterSymbol (regular smooth_density jet_regular axis flux_direction)
open GravitySymbol (Input)
open Repair.JetVariation (velocity fluxD)
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open CoupledSymbol (State Stationary)


namespace Obstruction
def lapseDir : V := EuclideanSpace.single 6 1

def probe (X : V) (r : ℝ) : OJet :=
  ((X,0,0,0),(0,0),(0,0),(0,Pi.single (0:I) (r,0)),0)

theorem same_canonical (X : V) (r : ℝ) :
    canonical (extract (probe X r)) = canonical (extract (probe X 0)) := rfl

theorem metric_fixed (X : V) (t : ℝ) : q (X + t • lapseDir) = q X := by
  ext i k
  have ne : index i k ≠ 6 := by fin_cases i <;> fin_cases k <;> decide
  simp [q,lapseDir,PiLp.single_apply,ne]

theorem lapse_value (X : V) (t : ℝ) : N (X + t • lapseDir) = N X + t := by
  simp [N,lapseDir]

def extra (X : V) (r : ℝ) := vol X / 2 * (Physical.inv X 0 0 * (r*r))

theorem density_gap (κ e μ : ℝ) (X : V) (r : ℝ) :
    continuumDensity κ e μ (probe X r) - continuumDensity κ e μ (probe X 0) =
      N X * extra X r := by
  simp [continuumDensity,probe,chargedD,dot,extra,Fin.sum_univ_three]

theorem force_gap (κ e μ : ℝ) (X : V) (hp : (q X).PosDef) (hn : 0 < N X) (r : ℝ) :
    ⟪lapseDir,(source κ e μ (probe X r)).1⟫ -
      ⟪lapseDir,(source κ e μ (probe X 0)).1⟫ = -extra X r := by
  let F := continuumDensity κ e μ
  have der (a : ℝ) : HasDerivAt (fun t : ℝ => F (probe (X+t • lapseDir) a))
      (grad F (probe X a) (onlyX lapseDir)) 0 := by
    have line : HasDerivAt (fun t : ℝ => probe X a+t • onlyX lapseDir) (onlyX lapseDir) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (onlyX lapseDir)).const_add
        (probe X a)
    have he (t : ℝ) : probe X a + t • onlyX lapseDir = probe (X+t • lapseDir) a := by
      simp [probe,onlyX]
    simp_rw [he] at line
    exact ((smooth_density κ e μ (probe X a) ⟨hp.det_pos,hn⟩).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have d := (der r).sub (der 0)
  have eq (t : ℝ) : F (probe (X+t • lapseDir) r)-F (probe (X+t • lapseDir) 0) =
      (N X+t)*extra X r := by
    unfold F
    rw [density_gap,lapse_value]
    simp only [extra,Physical.inv,vol,metric_fixed]
  have target : HasDerivAt (fun t : ℝ => (N X+t)*extra X r) (extra X r) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add (N X)).mul_const (extra X r))
  simp only [Pi.sub_def,eq] at d
  have h := d.unique target
  have z (a : ℝ) (i : I) : onlyX ((probe X a).1.2.2.1 i) = 0 := rfl
  simp [source_P,z]
  change -grad F _ _ + grad F _ _ = _
  rw [← h]
  ring

theorem no_factor (κ e μ : ℝ) (X : V) (hp : (q X).PosDef) (hn : 0 < N X)
    (r : ℝ) (hr : r ≠ 0) :
    ¬ ∃ G : CanonicalPoint → V, ∀ a ∈ ({0,r} : Set ℝ),
      G (canonical (extract (probe X a))) = (source κ e μ (probe X a)).1 := by
  rintro ⟨G,h⟩
  have eq := force_gap κ e μ X hp hn r
  rw [← h r (by simp),← h 0 (by simp),same_canonical,sub_self] at eq
  have hi : 0 < Physical.inv X 0 0 := hp.inv.diag_pos
  have hv : 0 < vol X := Real.sqrt_pos.mpr hp.det_pos
  have hpos : 0 < extra X r := mul_pos (half_pos hv) (mul_pos hi (mul_self_pos.mpr hr))
  exact (neg_lt_zero.mpr hpos).ne eq.symm

def constantState (X : V) (r : ℝ) : SpaceTime → State := fun _ => extract (probe X r)

theorem rebuilt (X : V) (r : ℝ) : rebuild (extract (probe X r)) = probe X r := by
  have hp := unpack_pack (X,(0:Plane))
  refine Prod.ext (Prod.ext (congrArg (fun x : V × Plane => x.1) hp) rfl)
    (Prod.ext (Prod.ext (congrArg (fun x : V × Plane => x.2) hp) rfl)
      (Prod.ext rfl (Prod.ext rfl ?_)))
  change MatterSymbol.skewB ![0,0,0] = 0
  funext i j
  fin_cases i <;> fin_cases j <;> simp [MatterSymbol.skewB]

theorem constant_rhs (κ e μ : ℝ) (X : V) (r : ℝ) (z : SpaceTime) :
    (canonical (rhs κ e μ (constantState X r) z)).1.2 = (source κ e μ (probe X r)).1 := by
  have ez (i) : spatialD (constantState X r) z i = 0 := by
    unfold spatialD constantState
    simp
  simp only [rhs,ez,map_zero,Finset.sum_const_zero,add_zero]
  unfold constantState
  rw [rebuilt]
  rfl

theorem no_local_factor (κ e μ : ℝ) (X : V) (hp : (q X).PosDef) (hn : 0 < N X)
    (z : SpaceTime) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ G : (SpaceTime → CanonicalPoint) → V, ∀ a : ℝ, |a| < ε →
      G (canonical ∘ constantState X a) =
        (canonical (rhs κ e μ (constantState X a) z)).1.2 := by
  rintro ⟨G,h⟩
  apply no_factor κ e μ X hp hn (ε/2) (half_pos hε).ne'
  refine ⟨fun p => G (fun _ => p),fun a ha => ?_⟩
  have hsmall : |a| < ε := by
    rcases Set.mem_insert_iff.mp ha with h0|h1
    · simpa only [h0,abs_zero] using hε
    · rw [Set.mem_singleton_iff.mp h1,abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  exact (h a hsmall).trans (constant_rhs κ e μ X a z)

#print axioms rebuilt
#print axioms constant_rhs
#print axioms no_local_factor
#print axioms same_canonical
#print axioms density_gap
#print axioms force_gap
#print axioms no_factor
end Obstruction
end EMKG.Full.GravityEquation
