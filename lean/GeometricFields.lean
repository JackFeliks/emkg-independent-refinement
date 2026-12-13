import InitialDataLift
import RicciPeriodicFields

/-! Canonical fields constructed from one smooth zero-shift spacetime and
temporal-gauge matter fields. A genuine Hamiltonian variational evolution on
these fields is a separate condition. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff
set_option maxHeartbeats 1500000

def temporalPotential (A : Axis → Field) : OneForm
  | none => 0
  | some i => A i

theorem temporalPotential_smooth {A : Axis → Field} (hA : ∀ i, ContDiff ℝ ∞ (A i)) :
    ∀ i, ContDiff ℝ ∞ (temporalPotential A i)
  | none => contDiff_const
  | some i => hA i

theorem temporalPotential_periodic {A : Axis → Field} (hA : ∀ i, FieldPeriodic (A i)) :
    ∀ i, FieldPeriodic (temporalPotential A i)
  | none => fun _ _ _ _ => rfl
  | some i => hA i

def liftedConfig (N : ℝ → ℝ) (γ : SpaceTime → Mat) (z : SpaceTime) : V :=
  packInitial (γ z,N z.1,0)

def secondForm (N : ℝ → ℝ) (γ : SpaceTime → Mat) (z : SpaceTime) : Mat :=
  fun i j => coordD none (fun w => γ w i j) z / (2*N z.1)

def geometricFields (κ : ℝ) (N : ℝ → ℝ) (γ : SpaceTime → Mat)
    (A : Axis → Field) (u v : Field) : Fields where
  X := liftedConfig N γ
  P z := initialMomentum κ (liftedConfig N γ z) (secondForm N γ z)
  A := A
  φ z := (u z,v z)
  p z := (vol (liftedConfig N γ z) / N z.1) • (coordD none u z,coordD none v z)
  E i z := (vol (liftedConfig N γ z) / N z.1) *
    ∑ j, (γ z)⁻¹ i j * faraday (temporalPotential A) z none (some j)

theorem liftedConfig_metric {N : ℝ → ℝ} {γ : SpaceTime → Mat} (hs : ∀ z, (γ z).IsSymm) (z) :
    q (liftedConfig N γ z) = γ z := q_packInitial _ (hs z).eq _ _

theorem secondForm_symmetric {N : ℝ → ℝ} {γ : SpaceTime → Mat} (hs : ∀ z, (γ z).IsSymm) (z) :
    (secondForm N γ z).transpose = secondForm N γ z := by
  ext i j
  have E : (fun w => γ w j i) = (fun w => γ w i j) :=
    funext fun w => congrFun (congrFun (hs w).eq i) j
  change coordD none (fun w => γ w j i) z / _ = coordD none (fun w => γ w i j) z / _
  rw [E]

theorem geometricFields_gravity (κ : ℝ) (N : ℝ → ℝ) (γ : SpaceTime → Mat)
    (A : Axis → Field) (u v : Field) (hs : ∀ z, (γ z).IsSymm) (z : SpaceTime) :
    let f := geometricFields κ N γ A u v
    q (f.X z) = γ z ∧ Physical.N (f.X z) = N z.1 ∧ shift (f.X z) = 0 ∧
    q (f.P z) = admPi κ (f.X z) (secondForm N γ z) ∧ Physical.N (f.P z) = 0 ∧ shift (f.P z) = 0 :=
  ⟨liftedConfig_metric hs z,rfl,shift_packInitial _ _ _,
    initialMomentum_geometric κ _ _ (secondForm_symmetric hs z),rfl,shift_packInitial _ _ _⟩

theorem liftedConfig_smooth {N : ℝ → ℝ} {γ : SpaceTime → Mat}
    (hn : ContDiff ℝ ∞ N) (hg : smoothEndSpatial γ) : ContDiff ℝ ∞ (liftedConfig N γ) :=
  packInitial.contDiff.comp ((contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hg i j).prodMk
    ((hn.comp contDiff_fst).prodMk contDiff_const))

theorem geometricFields_regular (κ : ℝ) {N : ℝ → ℝ} {γ : SpaceTime → Mat}
    (hn : ContDiff ℝ ∞ N) (pos : ∀ t, 0 < N t) (hg : smoothEndSpatial γ)
    (hs : ∀ z, (γ z).IsSymm) (det : ∀ z, 0 < (γ z).det)
    {A : Axis → Field} {u v : Field} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : RegularFields (geometricFields κ N γ A u v) := by
  let X := liftedConfig N γ
  have hX : ContDiff ℝ ∞ X := liftedConfig_smooth hn hg
  have qX (z) : q (X z) = γ z := liftedConfig_metric hs z
  have hdet (z) : 0 < (q (X z)).det := qX z ▸ det z
  have hN : ContDiff ℝ ∞ (fun z : SpaceTime => N z.1) := hn.comp contDiff_fst
  have hvol : ContDiff ℝ ∞ (fun z => vol (X z)) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_vol hX.contDiffAt (hdet z)
  have fvol := hvol.div hN (fun z => (pos z.1).ne')
  have hk (i j) : ContDiff ℝ ∞ (fun z => secondForm N γ z i j) :=
    (smooth_coordD (hg i j) none).div (contDiff_const.mul hN) (fun z => mul_ne_zero (by norm_num) (pos z.1).ne')
  have gi (i j : Axis) : ContDiff ℝ ∞ (fun z => (γ z)⁻¹ i j) := by
    simp_rw [← qX]
    exact contDiff_iff_contDiffAt.mpr fun z => cd_inv hX.contDiffAt (hdet z) i j
  exact ⟨hX,initialMomentum_smooth κ hX hk hdet,hA,hu.prodMk hv,fun i =>
    fvol.mul (ContDiff.sum fun j _ => (gi i j).mul ((smooth_faraday (temporalPotential_smooth hA)) none (some j))),
    fvol.smul ((smooth_coordD hu none).prodMk (smooth_coordD hv none)),hdet,fun z => pos z.1⟩

theorem geometricFields_periodic (κ : ℝ) (N : ℝ → ℝ) {γ : SpaceTime → Mat}
    (hg : smoothEndSpatial γ) (pg : FieldPeriodic γ) {A : Axis → Field} {u v : Field}
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (pA : ∀ i, FieldPeriodic (A i)) (pu : FieldPeriodic u) (pv : FieldPeriodic v) :
    PeriodicFields (geometricFields κ N γ A u v) := by
  have pX : FieldPeriodic (liftedConfig N γ) := by
    intro t x y h
    simp only [liftedConfig,pg t x y h]
  have pc (i j : Axis) : FieldPeriodic (fun z => γ z i j) := fun t x y h =>
    congrArg (fun M : Mat => M i j) (pg t x y h)
  have pk : FieldPeriodic (secondForm N γ) := by
    intro t x y h
    ext i j
    simp only [secondForm,coordD_periodic (hg _ _) (pc _ _) none t x y h]
  have pF : FieldPeriodic (faraday (temporalPotential A)) := by
    intro t x y h
    ext i j
    simp only [faraday,coordD_periodic (temporalPotential_smooth hA _) (temporalPotential_periodic pA _) _ t x y h]
  refine ⟨pX,?_,pA,fun t x y h => Prod.ext (pu t x y h) (pv t x y h),?_,?_⟩
  · intro t x y h
    simp only [geometricFields,pX t x y h,pk t x y h]
  · intro i t x y h
    simp only [geometricFields,pX t x y h,pg t x y h,pF t x y h]
  · intro t x y h
    simp only [geometricFields,pX t x y h,coordD_periodic hu pu none t x y h,coordD_periodic hv pv none t x y h]

#print axioms geometricFields_regular
#print axioms geometricFields_periodic
end EMKG.Full.Geometry.Subsidiary
