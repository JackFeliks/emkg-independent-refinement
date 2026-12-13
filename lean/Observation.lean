import LinearSamples

/-! A uniform estimate for the actual staggered observation. The speed bound
and the state bound can use the same result. All input slots may be Lipschitz.
Each raw curl costs at most twice the common spatial Lipschitz constant. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Repair.Midpoint Repair.Midpoint.Gauge
open scoped Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {b : ℝ} {n : ℕ}

private structure Site (f : Spatial → E) (b : ℝ) : Prop where
  bd : ∀ x, ‖f x‖ ≤ b
  lip : ∀ x y, ‖f x-f y‖ ≤ b*‖x-y‖
  per : ∀ x y : Spatial, (∀ j, ∃ k : ℤ, x j = y j + (k : ℝ)*(2*π)) → f x = f y

private structure GridSite (n : ℕ) (f : Grid n → E) (b : ℝ) : Prop where
  bd : ∀ x, ‖f x‖ ≤ b
  fd : ∀ i x, ‖f (moves n i x)-f x‖ ≤ b*spacing n

private theorem Site.fst {f : Spatial → E × F} (h : Site f b) :
    Site (fun x => (f x).1) b :=
  ⟨fun x => (norm_fst_le (f x)).trans (h.bd x),
   fun x y => (norm_fst_le (f x - f y)).trans (h.lip x y),
   fun x y hp => congrArg Prod.fst (h.per x y hp)⟩

private theorem Site.snd {f : Spatial → E × F} (h : Site f b) :
    Site (fun x => (f x).2) b :=
  ⟨fun x => (norm_snd_le (f x)).trans (h.bd x),
   fun x y => (norm_snd_le (f x - f y)).trans (h.lip x y),
   fun x y hp => congrArg Prod.snd (h.per x y hp)⟩

private theorem Site.atAxis {f : Spatial → Axis → E} (h : Site f b) (i : Axis) :
    Site (fun x => f x i) b :=
  ⟨fun x => (norm_le_pi_norm (f x) i).trans (h.bd x),
   fun x y => (norm_le_pi_norm (f x - f y) i).trans (h.lip x y),
   fun x y hp => congrFun (h.per x y hp) i⟩

private theorem Site.cont {f : Spatial → E} (h : Site f b) :
    Continuous f := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (h.bd 0)
  have hl : LipschitzWith ⟨b,hb⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact h.lip x y
  exact hl.continuous

private theorem Site.grid {f : Spatial → E} (h : Site f b) (n : ℕ) :
    GridSite n (fun x => f (location n x)) b := by
  refine ⟨fun _ => h.bd _,?_⟩
  intro i x
  have hb : 0 ≤ b := (norm_nonneg _).trans (h.bd 0)
  rw [← h.per _ _ (forward_location_periodic n i x)]
  exact (h.lip _ _).trans (mul_le_mul_of_nonneg_left (forward_location_dist n i x) hb)

private theorem Site.shift {f : Spatial → E} (h : Site f b) (v : Spatial) :
    Site (fun x => f (x+v)) b := by
  refine ⟨fun _ => h.bd _,?_,?_⟩
  · intro x y
    simpa only [add_sub_add_right_eq_sub] using h.lip (x+v) (y+v)
  · intro x y hp
    apply h.per
    intro i
    obtain ⟨j,hj⟩ := hp i
    refine ⟨j,?_⟩
    rw [Pi.add_apply,Pi.add_apply,hj]
    ring

private theorem Site.average {f : Spatial → ℝ} (h : Site f b) (v : Spatial) (s : ℝ) :
    Site (fun x => edgeAverage f v (s,x)) b := by
  constructor
  · intro x
    unfold edgeAverage
    simpa only [sub_zero,abs_one,mul_one] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
        (f:=fun θ => f (x + (θ*s) • v)) (fun _ _ => h.bd _))
  · intro x y
    have hc (z : Spatial) : Continuous (fun θ : ℝ => f (z + (θ*s) • v)) :=
      h.cont.comp (by fun_prop)
    unfold edgeAverage
    rw [← intervalIntegral.integral_sub ((hc x).intervalIntegrable _ _)
      ((hc y).intervalIntegrable _ _)]
    simpa only [sub_zero,abs_one,mul_one] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
        (f:=fun θ => f (x + (θ*s) • v) - f (y + (θ*s) • v))
          (fun θ _ => (h.shift ((θ*s) • v)).lip x y))
  · intro x y hp
    apply intervalIntegral.integral_congr
    intro θ _
    exact (h.shift ((θ*s) • v)).per x y hp

private theorem GridSite.rev {f : Grid n → E} (h : GridSite n f b) (i : Axis) (x : Grid n) :
    ‖f ((moves n i).symm x) - f x‖ ≤ b*spacing n := by
  rw [norm_sub_rev]
  simpa only [Equiv.apply_symm_apply] using h.fd i ((moves n i).symm x)

private theorem GridSite.turnDiff {f : Grid n → E} (h : GridSite n f b) (σ : Bool)
    (i : Axis) (x : Grid n) : ‖f (turn (moves n) σ i x)-f x‖ ≤ b*spacing n := by
  cases σ
  · exact h.rev i x
  · exact h.fd i x

private theorem signedInv (n : ℕ) (σ : Bool) :
    ‖(step (spacing n) σ)⁻¹‖ = (spacing n)⁻¹ := by
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  rw [norm_inv]
  cases σ <;> simp [step, Real.norm_of_nonneg hh.le]

private theorem GridSite.slope [NormedSpace ℝ E] {f : Grid n → E} (h : GridSite n f b) (σ : Bool)
    (i : Axis) (x : Grid n) :
    ‖(step (spacing n) σ)⁻¹ • (f (turn (moves n) σ i x)-f x)‖ ≤ b := by
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  rw [norm_smul,signedInv,inv_mul_le_iff₀ hh,mul_comm]
  exact h.turnDiff σ i x

private theorem GridSite.centers [NormedSpace ℝ E] {f : Grid n → E}
    (h : GridSite n f b) (i : Axis) (x : Grid n) :
    ‖(2*spacing n)⁻¹ • (f (moves n i x) - f ((moves n i).symm x))‖ ≤ b ∧
    ‖(2*spacing n)⁻¹ • (f (moves n i x) + f ((moves n i).symm x) - (2:ℝ) • f x)‖ ≤ b := by
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have bd := add_le_add (h.fd i x) (h.rev i x)
  rw [show b*spacing n + b*spacing n = 2*spacing n*b by ring] at bd
  have hp : 0 < 2 * spacing n := by positivity
  rw [norm_smul,norm_smul,norm_inv,Real.norm_of_nonneg hp.le,
      inv_mul_le_iff₀ hp,inv_mul_le_iff₀ hp]
  constructor
  · rw [← sub_sub_sub_cancel_right _ _ (f x)]
    exact (norm_sub_le _ _).trans bd
  · rw [show f (moves n i x) + f ((moves n i).symm x) - (2:ℝ) • f x =
        (f (moves n i x)-f x) + (f ((moves n i).symm x)-f x) by module]
    exact (norm_add_le _ _).trans bd

private theorem signedEdge {a : Edges (Grid n)} (h : ∀ i, GridSite n (a i) b)
    (σ : Bool) (i : Axis) : GridSite n (edge (moves n) σ a i) b := by
  cases σ
  · refine ⟨fun x => (h i).bd ((moves n i).symm x),?_⟩
    intro j x
    have eq : (moves n i).symm (moves n j x) = moves n j ((moves n i).symm x) := by
      apply (moves n i).injective
      rw [Equiv.apply_symm_apply, moves_commute n i j, Equiv.apply_symm_apply]
    change ‖a i ((moves n i).symm (moves n j x)) - a i ((moves n i).symm x)‖ ≤ _
    rw [eq]
    exact (h i).fd _ _
  · exact h i

private theorem curl {a : Edges (Grid n)} (h : ∀ i, GridSite n (a i) b)
    (σ : Bool) (i j : Axis) (x : Grid n) :
    ‖rawCurl (moves n) (spacing n) σ a i j x‖ ≤ 2*b := by
  have bd (p q : Axis) : ‖(edge (moves n) σ a p (turn (moves n) σ q x) -
      edge (moves n) σ a p x) / step (spacing n) σ‖ ≤ b := by
    simpa only [smul_eq_mul,div_eq_inv_mul] using (signedEdge h σ p).slope σ q x
  rw [rawCurl,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (bd _ _) (bd _ _))

private theorem onSigned (y : State (Grid n)) (x : Grid n) (σ : Bool) (hb : 0 ≤ b)
    (ha : ∀ i, GridSite n (y.1.1 i) b) (he : ∀ i, GridSite n (y.2.1 i) b)
    (hφ : GridSite n y.1.2 b) :
    ‖MatterLift.signed (moves n) (spacing n) σ x y‖ ≤ 2*b := by
  have two : b ≤ 2*b := by linarith
  have nn := hb.trans two
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,
    norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact (pi_norm_le_iff_of_nonneg nn).mpr fun i => ((signedEdge ha σ i).bd x).trans two
  · exact (pi_norm_le_iff_of_nonneg nn).mpr fun i => ((signedEdge he σ i).bd x).trans two
  · exact (pi_norm_le_iff_of_nonneg nn).mpr fun i =>
      (hφ.bd (turn (moves n) σ i x)).trans two
  · exact (pi_norm_le_iff_of_nonneg nn).mpr fun i => (hφ.slope σ i x).trans two
  · exact (pi_norm_le_iff_of_nonneg nn).mpr fun i =>
      (pi_norm_le_iff_of_nonneg nn).mpr fun j => curl ha σ i j x

private theorem grid_obs (y : Phase (Grid n)) (x : Grid n) (hb : 0 ≤ b)
    (hX : GridSite n y.1.1 b) (hP : GridSite n y.1.2 b)
    (ha : ∀ i, GridSite n (y.2.1.1 i) b) (he : ∀ i, GridSite n (y.2.2.1 i) b)
    (hφ : GridSite n y.2.1.2 b) (hp : GridSite n y.2.2.2 b) :
    ‖J (moves n) (spacing n) x y‖ ≤ 2*b := by
  have two : b ≤ 2*b := by linarith
  have nn := hb.trans two
  change ‖((0:ℝ),observeG (moves n) (spacing n) x y.1,
    MatterLift.extract (moves n) (spacing n) x y.2)‖ ≤ _
  refine norm_prod_le_iff.mpr ⟨by simpa only [norm_zero] using nn,
    norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · refine norm_prod_le_iff.mpr ⟨(hX.bd x).trans two,
      norm_prod_le_iff.mpr ⟨(hP.bd x).trans two,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩⟩
    · exact (pi_norm_le_iff_of_nonneg nn).mpr fun i => (hX.centers i x).1.trans two
    · exact (pi_norm_le_iff_of_nonneg nn).mpr fun i => (hX.centers i x).2.trans two
  · exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨(hφ.bd x).trans two,(hp.bd x).trans two⟩,
      norm_prod_le_iff.mpr ⟨onSigned y.2 x true hb ha he hφ,onSigned y.2 x false hb ha he hφ⟩⟩

/-- The factor 2 accounts for the two ordered link differences of a raw curl.
All the other observations are bounded by b, including the complementary
gravitational difference. The bound also holds across the periodic seam. -/
theorem observed_sampler (n : ℕ) (i : Grid n) (u : Spatial → CanonicalPoint) (b : ℝ)
    (hb : 0 ≤ b) (hu : ∀ x, ‖u x‖ ≤ b) (hl : ∀ x y, ‖u x - u y‖ ≤ b*‖x-y‖)
    (hp : ∀ x y : Spatial, (∀ j, ∃ k : ℤ, x j = y j + (k : ℝ)*(2*π)) → u x = u y) :
    ‖J (moves n) (spacing n) i (sliceSampler n u)‖ ≤ 2*b := by
  let g : Fields := ⟨fun z => (u z.2).1.1,fun z => (u z.2).1.2,
    fun j z => (u z.2).2.1.1 j,fun z => (u z.2).2.1.2,
    fun j z => (u z.2).2.2.1 j,fun z => (u z.2).2.2.2⟩
  have h : Site u b := ⟨hu,hl,hp⟩
  have hc : ∀ j, Continuous (g.A j) :=
    fun j => (h.snd.fst.fst.atAxis j).cont.comp continuous_snd
  change ‖J _ _ _ (sliceSampler n (canonicalSlice g 0))‖ ≤ _
  rw [sliceSampler_eq_of_continuous n g 0 hc]
  exact grid_obs _ i hb (h.fst.fst.grid n) (h.fst.snd.grid n)
    (fun j => ((h.snd.fst.fst.atAxis j).average (direction j).2 (spacing n)).grid n)
    (fun j => ((h.snd.snd.fst.atAxis j).shift ((spacing n/2) • (direction j).2)).grid n)
    (h.snd.fst.snd.grid n) (h.snd.snd.snd.grid n)

#print axioms observed_sampler

end EMKG.Full.PositiveStep
