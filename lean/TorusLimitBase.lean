import TorusBounds
import TorusPickBase
import TorusEnergyBase

/-! A single ultrafilter for all orders and the entire slab. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {r : ℝ} {K : Set E} {d : Spatial → E}
open SmoothLimit Metric
variable [FiniteDimensional ℝ E] {u v : Family E}

def evalGrid (u : Family E) (n : ℕ) (z : SpaceTime) : E :=
  u n z.1 (pick n z.2)

def out (u : Family E) : SpaceTime → E := limField (evalGrid u)

def TimeLimit (r : ℝ) (u : Family E) : Prop :=
  ∀ t ∈ Ioo (-r) r, ∀ x : Spatial,
    Tendsto (fun p : ℕ × ℝ => evalGrid u p.1 (p.2,x))
      (tailFilter ×ˢ 𝓝 t) (𝓝 (out u (t,x)))

theorem UniformJets.point (B : UniformJets r u) {t : ℝ} (ht : t ∈ Icc (-r) r) (x : Spatial) :
    Tendsto (fun n => evalGrid u n (t,x)) tailFilter (𝓝 (out u (t,x))) := by
  obtain ⟨C,_,D⟩ := B []
  let a := fun n => evalGrid u n (t,x)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hc : closedBall (0 : E) C ∈ U.map a := by
    change ∀ᶠ n in tailFilter, a n ∈ closedBall (0 : E) C
    exact Eventually.of_forall fun n => mem_closedBall.mpr
      (by rw [dist_zero_right]; exact D n t ht (pick n x))
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0 : E) C).ultrafilter_le_nhds' _ hc
  have P : Tendsto a tailFilter (𝓝 y) := hy
  change Tendsto a tailFilter (𝓝 (tailFilter.limUnder a))
  rw [P.limUnder_eq]
  exact P

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem out_periodic (u : Family E) : FieldPeriodic (out u) := by
  intro t x y h
  have E : (fun n => pick n x) = fun n => pick n y := funext fun n => pick_periodic n t x y h
  simp only [out,limField,evalGrid,congrFun E]

theorem Grids.trace (U : Grids r K A g d u) (hd : ContDiff ℝ ∞ d)
    (hp : FieldPeriodic (fun z => d z.2)) (x : Spatial) : out u (0,x) = d x := by
  have H := U.bounded.point (show (0:ℝ) ∈ Icc (-r) r from ⟨neg_nonpos.mpr U.pos.le,U.pos.le⟩) x
  apply tendsto_nhds_unique H
  simpa only [evalGrid,U.initial] using (sample_pick hd hp x).mono_left tail_le

theorem Grids.in_range (U : Grids r K A g d u) {t : ℝ} (ht : t ∈ Icc (-r) r)
    (x : Spatial) : out u (t,x) ∈ K :=
  U.compact.isClosed.mem_of_tendsto (U.bounded.point ht x)
    (Eventually.of_forall fun n => U.values n t ht (pick n x))

theorem Grids.time (U : Grids r K A g d u) (w : List Axis) :
    TimeLimit r (derivGrid w u) := by
  intro t h x
  have ht := Ioo_subset_Icc_self h
  obtain ⟨M,_,D⟩ := U.speeds w
  have L := (U.bounded.derivGrid w).point ht x
  have T : Tendsto (fun p : ℕ × ℝ => M * ‖p.2 - t‖) (tailFilter ×ˢ 𝓝 t) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=M)).mul
      ((tendsto_snd (f:=tailFilter) (g:=𝓝 t)).sub tendsto_const_nhds (b:=t)).norm
  refine (L.comp tendsto_fst).congr_dist ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ T
  filter_upwards [tendsto_snd.eventually (isOpen_Ioo.eventually_mem h)] with p hp
  have H := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
    (f:=fun s => derivGrid w u p.1 s (pick p.1 x))
    (fun s hs => (U.deriv w p.1 s hs _).differentiableAt)
    (fun s hs => by rw [(U.deriv w p.1 s hs _).deriv]; exact D p.1 s hs _)
    ht (Ioo_subset_Icc_self hp)
  rw [dist_comm,dist_eq_norm]
  exact H

end EMKG.Full.Geometry.Charged.Jets.Torus
