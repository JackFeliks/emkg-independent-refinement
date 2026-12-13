import RegUnit
import RegExample
import MagneticJoin

/-! A reader's check of the public interpretation. Import the original
theorem and derive the three endpoint tests at a common pair of cutoffs.
Only the preferred successor is required to satisfy StepBounds. -/

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy.Reader
open Set Filter PositiveStep Selector
open scoped ContDiff Topology Real
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open Repair.Midpoint.Gauge (dot)
open Algebra
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def PrefixCheck (κ e μ t : ℝ) (seed : Seed) : Prop :=
  ∃ (U : Region) (B : ℝ), 0 ≤ B ∧ ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀,
    (∃ x, Accepted κ e μ t n N seed N x ∧
      ∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
    ∀ m < N, ∀ x, Accepted κ e μ t n N seed m x →
      ∃ y, Accept κ e μ t n N (x m) y ∧
        StepBounds (moves n) (spacing n) κ B (t/N) (x m) y ∧
        Inside (moves n) (spacing n) U (x m) ∧ Inside (moves n) (spacing n) U y ∧
        (∀ z, Accept κ e μ t n N (x m) z → z = y) ∧
        (∀ z, Inside (moves n) (spacing n) U z →
          Update (moves n) (spacing n) κ e μ (t/N) (x m) z → z = y)

theorem read_prefix {κ e μ t : ℝ} {b f : Fields} {seed : Seed}
    (h : Independent κ e μ t b f seed) : PrefixCheck κ e μ t seed := by
  obtain ⟨U,_,_,_,B,_,_,_,hB,_,_,_,_,_,⟨n₀,N₀,meshes⟩,_⟩ := h.joint
  refine ⟨U,B,hB,n₀,N₀,?_⟩
  intro n hn N hN
  have mesh := meshes n hn N hN
  let a := freePath κ e μ t seed (n,N)
  refine ⟨⟨a,(mesh.prefixes N le_rfl a).mpr (fun _ _ => rfl),mesh.free.inside⟩,?_⟩
  intro m hm x ac
  rw [(mesh.prefixes m hm.le x).mp ac m le_rfl]
  exact ⟨a (m+1),(mesh.free.only m hm _).mpr rfl,mesh.free.steps m hm,
    mesh.free.inside m hm.le,mesh.free.inside (m+1) hm,
    fun z hz => (mesh.free.only m hm z).mp hz,mesh.free.determined.unique m hm⟩

theorem read_both (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ T : ℝ, 0 < T ∧ (∃ A seed, Corrected e (initial d) A seed) ∧
        ∀ t ∈ Ioc 0 T,
          (∀ A seed, Corrected e (initial d) A seed → PrefixCheck κ e μ t seed) ∧
          ((∀ x ∈ cube, dot ((initial d).φ (0,x)) ((initial d).φ (0,x)) = 1) →
            PrefixCheck κ e μ t (initialGrid e (initial d))) := by
  obtain ⟨δ,pδ,start⟩ := both_initializations s ord
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨T,_,ht,_,init,all⟩ := start κ e μ hk he d hd hp ha hc sm
  refine ⟨T,ht,init,?_⟩
  intro t h
  obtain ⟨_,corr,proj⟩ := all t h
  exact ⟨fun A seed good => read_prefix (corr A seed good),fun unit => read_prefix (proj unit)⟩

/-- Even on the sequence n = N² the two lower cutoffs hold eventually.
The ratio then exceeds any fixed real bound. -/
theorem square_grid (t : ℝ) (ht : 0 < t) (n₀ N₀ : ℕ) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, n₀ ≤ N^2 ∧ N₀ ≤ N ∧ R < (t / N) / spacing (N^2) := by
  obtain ⟨p,hp⟩ := exists_nat_gt (R * (2 * Real.pi) / t)
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop N₀,
    eventually_ge_atTop p, eventually_ge_atTop 1] with N hn hN hpn hone
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hone)
  have lim := (div_lt_iff₀ ht).mp (hp.trans_le (Nat.cast_le.mpr hpn : (p:ℝ) ≤ N))
  refine ⟨hn.trans (by nlinarith),hN,?_⟩
  have hpos : 0 < spacing (N^2) := Repair.ProductWords.step_pos _
  apply (lt_div_iff₀ hpos).mpr
  unfold spacing Repair.ProductWords.step
  push_cast
  field_simp
  nlinarith [mul_lt_mul_of_pos_right lim pos]

/-- Along n = N² the ratio eventually exceeds any given bound.
An accepted path exists and every reached nonterminal prefix has
a unique accepted successor on each of these meshes. -/
theorem large_ratio {κ e μ t : ℝ} {seed : Seed}
    (h : PrefixCheck κ e μ t seed) (ht : 0 < t) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, R < (t / N) / spacing (N^2) ∧
      (∃ x, Accepted κ e μ t (N^2) N seed N x) ∧
      ∀ m < N, ∀ x, Accepted κ e μ t (N^2) N seed m x →
        ∃! y, Accept κ e μ t (N^2) N (x m) y := by
  obtain ⟨_,_,_,n₀,N₀,ok⟩ := h
  filter_upwards [square_grid t ht n₀ N₀ R] with N hN
  obtain ⟨⟨a,full,_⟩,nextStep⟩ := ok _ hN.1 _ hN.2.1
  refine ⟨hN.2.2,⟨a,full⟩,?_⟩
  intro m hm x ac
  obtain ⟨y,accept,_,_,_,only,_⟩ := nextStep m hm x ac
  exact ⟨y,accept,only⟩

/-- Direct specialization to a seed with no nonidentity translation. -/
theorem transverse_case :
    (∀ n, ∀ d : Grid n, translate d (transverseSeed n) = transverseSeed n → d = 0) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ j, fieldValue f (0,j) = transverseData j) ∧
      ∀ t ∈ Ioc 0 T, Independent 3 1 (1/2) t (initial transverseData) f transverseSeed := by
  obtain ⟨δ,pδ,start⟩ := both_initializations 4 le_rfl
  obtain ⟨T,f,pT,eq,_,run⟩ := start 3 1 (1/2) (by norm_num) one_ne_zero transverseData
    electric_smooth electric_periodic electric_admissible electric_constraints
    (electric_small _ pδ.le)
  exact ⟨transverse_trivial,T,f,pT,eq,fun t ht => (run t ht).2.1 0 _ transverse_corrected⟩

open Subsidiary

/-- A slice where the unit-scalar projection applies, on the same
short development as every allowed correction. -/
theorem magnetic_case :
    let d := magneticSlice magneticExample 1 2 1
    ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ j, fieldValue f (0,j) = d j) ∧
      (∃ A seed, Corrected 2 (initial d) A seed) ∧
      ∀ t ∈ Ioc 0 T,
        (∀ A seed, Corrected 2 (initial d) A seed → Independent 1 2 1 t (initial d) f seed) ∧
        Independent 1 2 1 t (initial d) f (initialGrid 2 (initial d)) := by
  let d := magneticExample
  let b := d.fields 1 2 1
  have H := d.regular 1 2 1
  obtain ⟨δ,pδ,start⟩ := both_initializations 4 le_rfl
  have sm : DataSmall 4 (magneticSlice d 1 2 1) δ :=
    (config_trace (f:=b) 4 δ (d:=magneticSlice d 1 2 1) (fun _ => rfl)).mp
      (flat_small 4 pδ.le (fun _ => config_flat))
  have a : Gowdy.config 1 1 ∈ admissibleConfigs := by
    refine ⟨Gowdy.metric_positive 1 1 zero_lt_one zero_lt_one,H.lapse (0,0),?_⟩
    simp [Timelike,config_flat,Length.flat_N,Length.flat_shift]
  have hd : ContDiff ℝ ∞ (magneticSlice d 1 2 1) :=
    (field_smooth H).comp (contDiff_const.prodMk contDiff_id)
  have hp : FieldPeriodic (fun z => magneticSlice d 1 2 1 z.2) :=
    field_periodic (d.periodic 1 2 1)
  obtain ⟨T,f,pT,eq,corr,run⟩ := start 1 2 1 one_ne_zero (by norm_num) _ hd hp (fun _ => a)
    (magnetic_constrained d one_ne_zero (by norm_num) 1) sm
  refine ⟨T,f,pT,eq,corr,fun t ht => ?_⟩
  exact ⟨(run t ht).2.1,(run t ht).2.2 (magnetic_unit d 1 2 1)⟩

/-- A check on interpolation. Nodal Gauss and the observed jump bound
give a sitewise estimate on each affine time cell of an accepted prefix. -/
theorem gauss_on_cells {κ e μ t : ℝ} {b f : Fields} {seed : Seed}
    (h : Independent κ e μ t b f seed) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ m ≤ N, ∀ x,
      Accepted κ e μ t n N seed m x → ∀ i < m, ∀ θ ∈ Icc (0:ℝ) 1, ∀ j,
        |rawGauss e (affine θ (x i) (x (i+1))) j| ≤ |e|/2 * ((t/N)*B)^2 := by
  obtain ⟨_,_,_,_,B,_,_,_,hB,_,_,_,_,_,⟨n₀,N₀,meshes⟩,_⟩ := h.joint
  refine ⟨B,hB,n₀,N₀,?_⟩
  intro n hn N hN m hm x ac i hi θ hθ j
  have mesh := meshes n hn N hN
  let a := freePath κ e μ t seed (n,N)
  have full : Accepted κ e μ t n N seed N a :=
    (mesh.prefixes N le_rfl a).mpr (fun _ _ => rfl)
  have zero := (mesh.all a (Or.inr full)).2.zero
  have eq := (mesh.prefixes m hm x).mp ac
  have lt := hi.trans_le hm
  rw [eq i hi.le,eq (i+1) hi]
  apply (affine_gauss_le e (a i) (a (i+1)) j (zero i lt.le j) (zero (i+1) lt j) hθ).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((mesh.free.steps i lt).2 j) 2) (by positivity)

#print axioms read_both
#print axioms square_grid
#print axioms large_ratio
#print axioms transverse_case
#print axioms magnetic_case
#print axioms gauss_on_cells
end EMKG.Full.Geometry.Charged.Jets.Cauchy.Reader
