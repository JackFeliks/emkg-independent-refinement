import Ellipticity
import Recovery
import PhysicalMatch

/-! The compatible frozen gravity symbol is conjugate to a transported
wave system. The conjugation uses the momentum and mixed Hessian blocks
of the physical density and leaves the spatial derivatives unchanged. -/

noncomputable section
namespace EMKG.Full.GravitySymbol
open Physical Finset
open Repair.JetVariation (reduced velocity fluxD principal_cancel shift_velocity)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192

abbrev Input := V × (I → V)

def change (κ : ℝ) (X : V) (x : Input) : Input :=
  (reduceData κ (X,x),x.2)

def restore (κ : ℝ) (X : V) (x : Input) : Input :=
  (recover κ (X,x),x.2)

theorem restore_change (κ : ℝ) (X : V) (hκ : κ ≠ 0) (hp : (q X).PosDef) (hn : 0 < N X)
    (x : Input) : restore κ X (change κ X x) = x :=
  Prod.ext (recover_reduced κ X x.1 x.2 hp hn (physical_match κ X hκ hp hn)) rfl

theorem change_restore (κ : ℝ) (X : V) (hκ : κ ≠ 0) (hp : (q X).PosDef) (hn : 0 < N X)
    (x : Input) : change κ X (restore κ X x) = x := by
  refine Prod.ext ?_ rfl
  simp only [restore,change,reduceData,reduced,recover,gaugeTerm,map_smul,
    (physical_match κ X hκ hp hn).repair,inv_smul_smul₀ (diagonal_speed_pos κ X hp hn 0).ne',
    sub_add_cancel]

def speedForm (κ : ℝ) (X : V) (y z : I → V) :=
  ∑ i, ∑ j, (wave κ).c i j X * inner ℝ (y i) (z j)

theorem speed_symm (κ : ℝ) (X : V) (y z : I → V) :
    speedForm κ X y z = speedForm κ X z y := by
  unfold speedForm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [wave_symmetric κ X j i,real_inner_comm]

def energy (κ : ℝ) (X : V) (x y : Input) :=
  inner ℝ x.1 y.1 + speedForm κ X x.2 y.2

def symmetrizer (κ : ℝ) (X : V) (x y : Input) :=
  energy κ X (change κ X x) (change κ X y)

theorem symmetrizer_symmetric (κ : ℝ) (X : V) (x y : Input) :
    symmetrizer κ X x y = symmetrizer κ X y x := by
  unfold symmetrizer energy
  rw [real_inner_comm,speed_symm]

def advection (κ : ℝ) (X : V) (ξ : I → ℝ) := ∑ i, (wave κ).β i X * ξ i

def divergence (κ : ℝ) (X : V) (ξ : I → ℝ) (y : I → V) :=
  ∑ i, ∑ j, (wave κ).c i j X • (ξ i • y j)

def ray (κ : ℝ) (X : V) (ξ : I → ℝ) (x : Input) : Input :=
  (advection κ X ξ • x.1 + divergence κ X ξ x.2,
    fun i => ξ i • x.1 + advection κ X ξ • x.2 i)

def principal (κ : ℝ) (X : V) (ξ : I → ℝ) (x : Input) : Input :=
  restore κ X (ray κ X ξ (change κ X x))

private theorem expand_ray (κ : ℝ) (X : V) (ξ : I → ℝ) (x y : Input) :
    energy κ X x (ray κ X ξ y) =
      advection κ X ξ * energy κ X x y +
        inner ℝ x.1 (divergence κ X ξ y.2) + inner ℝ y.1 (divergence κ X ξ x.2) := by
  unfold energy ray
  simp only [inner_add_right,real_inner_smul_right]
  rw [speed_symm κ X x.2,speed_symm κ X x.2]
  simp only [speedForm,divergence,inner_sum,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,mul_add,sum_add_distrib]
  have hid : (∑ i, ∑ j, (wave κ).c i j X * (advection κ X ξ * inner ℝ (y.2 i) (x.2 j))) =
      advection κ X ξ * ∑ i, ∑ j, (wave κ).c i j X * inner ℝ (y.2 i) (x.2 j) := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hid]
  ring

theorem principal_symmetric (κ : ℝ) (X : V) (hκ : κ ≠ 0) (hp : (q X).PosDef) (hn : 0 < N X)
    (ξ : I → ℝ) (x y : Input) :
    symmetrizer κ X x (principal κ X ξ y) = symmetrizer κ X y (principal κ X ξ x) := by
  simp only [symmetrizer,principal,change_restore κ X hκ hp hn,expand_ray]
  have eq := symmetrizer_symmetric κ X x y
  unfold symmetrizer at eq
  rw [eq]
  ring

theorem speed_sum (κ : ℝ) (X : V) (y : I → V) :
    speedForm κ X y y = ∑ k : Fin 10, quadratic X (fun i => y i k) := by
  unfold speedForm quadratic
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_sum]
  rw [sum_comm (f:=fun i k => ∑ j, N X ^ 2 * inv X k j * y k i * y j i)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  simp only [wave]
  ring

theorem speed_positive (κ : ℝ) (X : V) (hp : (q X).PosDef) (hn : 0 < N X)
    (y : I → V) (hy : y ≠ 0) : 0 < speedForm κ X y y := by
  rw [speed_sum]
  have some : ∃ k : Fin 10, (fun i => y i k) ≠ (0 : I → ℝ) := by
    by_contra! h
    apply hy
    funext i
    ext k
    exact congrFun (h k) i
  obtain ⟨k,hk⟩ := some
  apply sum_pos' _ ⟨k,mem_univ _,quadratic_pos _ _ hp hn hk⟩
  intro l _
  by_cases h : (fun i => y i l) = (0 : I → ℝ)
  · rw [h]
    simp [quadratic]
  exact (quadratic_pos _ _ hp hn h).le

theorem symmetrizer_positive (κ : ℝ) (X : V) (hκ : κ ≠ 0) (hp : (q X).PosDef) (hn : 0 < N X)
    {x : Input} (hx : x ≠ 0) : 0 < symmetrizer κ X x x := by
  unfold symmetrizer energy
  rw [real_inner_self_eq_norm_sq]
  by_cases h : (change κ X x).2 = 0
  · have nz : (change κ X x).1 ≠ 0 := by
      intro hz
      have e : change κ X x = 0 := Prod.ext hz h
      apply hx
      rw [← restore_change κ X hκ hp hn x,e]
      simp [restore,recover,gaugeTerm]
    rw [h]
    simpa [speedForm] using pow_pos (norm_pos_iff.mpr nz) 2
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (speed_positive κ X hp hn _ h)

theorem scale_energy (κ : ℝ) (X : V) (x : Input) (a : ℝ) :
    symmetrizer κ X (a • x) (a • x) = a^2 * symmetrizer κ X x x := by
  have sm : change κ X (a • x) = a • change κ X x := by
    refine Prod.ext ?_ rfl
    simp only [change,reduceData,reduced,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,
      smul_add,smul_sum]
  unfold symmetrizer
  rw [sm]
  simp only [energy,speedForm,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,real_inner_smul_left,
    real_inner_smul_right,mul_add,mul_sum]
  refine congrArg₂ (· + ·) (by ring) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  ring

theorem uniform_positive (κ : ℝ) (S : Set V) (hκ : κ ≠ 0) (hc : IsCompact S)
    (hp : ∀ X ∈ S, (q X).PosDef) (hn : ∀ X ∈ S, 0 < N X) :
    ∃ c : ℝ, 0 < c ∧ ∀ X ∈ S, ∀ x : Input, c*‖x‖^2 ≤ symmetrizer κ X x x := by
  let L := S ×ˢ Metric.sphere (0 : Input) 1
  let A (p : V × Input) := symmetrizer κ p.1 p.2 p.2
  have hL : IsCompact L := hc.prod (isCompact_sphere _ _)
  have cont : ContinuousOn A L := by
    intro z hz
    have hu : ContinuousAt (reduceData κ) z :=
      (reduceData_order 1 κ z (hp z.1 hz.1).det_pos (hn z.1 hz.1)).continuousAt
    have hi (i j : I) : ContinuousAt (fun p : V × Input => (wave κ).c i j p.1) z :=
      (wave_metric_regular κ z.1 (hp z.1 hz.1).det_pos (hn z.1 hz.1) i j).continuousAt.comp
        continuousAt_fst
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun p : V × Input => inner ℝ (reduceData κ p) (reduceData κ p) +
      ∑ i, ∑ j, (wave κ).c i j p.1 * inner ℝ (p.2.2 i) (p.2.2 j)) z
    fun_prop
  have pos : ∀ z ∈ L, 0 < A z := by
    intro z hz
    refine symmetrizer_positive κ z.1 hκ (hp z.1 hz.1) (hn z.1 hz.1) ?_
    intro he
    simpa [he] using hz.2
  obtain ⟨c,hc',hmin⟩ := hL.exists_forall_le' cont pos
  refine ⟨c,hc',?_⟩
  intro X hx x
  by_cases h : x = 0
  · have eq := scale_energy κ X x 0
    simpa [h] using eq.ge
  have unit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Input) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have he := hmin (X,‖x‖⁻¹ • x) ⟨hx,unit⟩
  change c ≤ symmetrizer κ X (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) at he
  rw [scale_energy,inv_pow,← div_eq_inv_mul] at he
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr h) _)).mp he

#print axioms scale_energy
#print axioms uniform_positive

/-- The unreduced rank-one Hamiltonian symbol on momentum and the
gradient slots. In the first component the three divergence symbols
are added. In the second the velocity is differentiated in each axis. -/
def frozen (H : Repair.JetVariation.Coeff) (X : V) (ξ : I → ℝ) (x : Input) : Input :=
  (∑ i, fluxD H X (ξ i • x.1) (ξ i • x.2) i,
    fun i => velocity H X (ξ i • x.1) (ξ i • x.2))

theorem compatible (κ : ℝ) (X : V) (hκ : κ ≠ 0) (hp : (q X).PosDef) (hn : 0 < N X)
    (ξ : I → ℝ) (x : Input) (curl : ∀ i j, ξ i • x.2 j = ξ j • x.2 i) :
    frozen (coeff κ) X ξ x = principal κ X ξ x := by
  have matchX := physical_match κ X hκ hp hn
  have red (i : I) : reduced (coeff κ) (wave κ) X (ξ i • x.1) (ξ i • x.2) =
      ξ i • (change κ X x).1 := by
    simp only [change,reduceData,reduced,Pi.smul_apply,map_smul,smul_add,smul_sum]
  have tr : change κ X (frozen (coeff κ) X ξ x) = ray κ X ξ (change κ X x) := by
    apply Prod.ext
    · have law := principal_cancel matchX (fun i => ξ i • x.1) (fun i => ξ i • x.2) curl
      simp only [sum_add_distrib,red] at law
      change reduced _ _ _ _ _ = advection κ X ξ • (change κ X x).1 +
        divergence κ X ξ x.2
      unfold reduced
      simp only [frozen,map_sum,advection,divergence,sum_smul,mul_smul]
      exact law
    · funext i
      change velocity _ _ _ _ = ξ i • (change κ X x).1 + advection κ X ξ • x.2 i
      rw [shift_velocity matchX,red]
      simp only [Pi.smul_apply,advection,sum_smul,mul_smul,curl i]
  unfold principal
  rw [← tr,restore_change κ X hκ hp hn]

theorem coupled_compatible (h κ e μ : ℝ) (X : V) (m : MatterLift.Slots) (W : Fibre)
    (hκ : κ ≠ 0) (hp : (q X).PosDef) (hn : 0 < N X)
    (ξ : I → ℝ) (x : Input) (curl : ∀ i j, ξ i • x.2 j = ξ j • x.2 i) :
    frozen (fullCoeff h κ e μ m W) X ξ x = principal κ X ξ x := by
  rw [fullCoeff_eq]
  exact compatible κ X hκ hp hn ξ x curl

#print axioms compatible
#print axioms coupled_compatible

#print axioms change_restore
#print axioms restore_change
#print axioms symmetrizer_symmetric
#print axioms principal_symmetric
#print axioms symmetrizer_positive
end EMKG.Full.GravitySymbol
