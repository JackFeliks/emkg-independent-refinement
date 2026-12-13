import TorusLimitBase

/-! The centered derivative and forward derivative have the same limit.
The nonlinear source and every first-order spatial coefficient pass to the limit. -/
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

def front (i : Axis) (u : Family E) : Family E := derivGrid [i] u

def backMean (i : Axis) (u : Family E) : Family E := fun n t => center n i (u n t)

omit [FiniteDimensional ℝ E] in
theorem center_error {n : ℕ} (u : Grid n → E) (i : Axis) (x : Grid n) :
    center n i u x - delta n i u x =
      (-(spacing n)/2) • delta n i (delta n i u) ((moves n i).symm x) := by
  rw [center_avg]
  conv => rhs; rw [delta,Equiv.apply_symm_apply,smul_smul]
  rw [show -(spacing n)/2 * (spacing n)⁻¹ = -(2:ℝ)⁻¹ from by
    have := (spacing_pos n).ne'
    field_simp]
  module

theorem Grids.center_time (U : Grids r K A g d u) (i : Axis)
    {t : ℝ} (h : t ∈ Ioo (-r) r) (x : Spatial) :
    Tendsto (fun p : ℕ × ℝ => evalGrid (backMean i u) p.1 (p.2,x))
      (tailFilter ×ˢ 𝓝 t) (𝓝 (out (front i u) (t,x))) := by
  obtain ⟨M,_,D⟩ := U.bounded [i,i]
  refine (U.time [i] t h x).congr_dist ?_
  have S : Tendsto (fun p : ℕ × ℝ => ‖-spacing p.1 / 2‖ * M)
      (tailFilter ×ˢ 𝓝 t) (𝓝 0) := by
    have T : Tendsto (fun p : ℕ × ℝ => spacing p.1) (tailFilter ×ˢ 𝓝 t) (𝓝 0) :=
      (spacing_limit.mono_left tail_le).comp tendsto_fst
    simpa using (T.neg.div_const 2).norm.mul_const M
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ S
  filter_upwards [tendsto_snd.eventually (isOpen_Ioo.eventually_mem h)] with p hp
  rw [dist_comm,dist_eq_norm]
  change ‖center p.1 i (u p.1 p.2) (pick p.1 x) - delta p.1 i (u p.1 p.2) (pick p.1 x)‖ ≤ _
  rw [center_error,norm_smul]
  exact mul_le_mul_of_nonneg_left (D p.1 p.2 (Ioo_subset_Icc_self hp) _) (norm_nonneg _)

def continuum (A : E → Axis → E → E) (g : E → E) (u : Family E) (z : SpaceTime) :=
  g (out u z) + ∑ i, A (out u z) i (out (front i u) z)

theorem Grids.rate_limit (U : Grids r K A g d u)
    (P : Symmetrized Ω H A g) (hi : K ⊆ Ω)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) (x : Spatial) :
    Tendsto (fun p : ℕ × ℝ => evalGrid (rate A g u) p.1 (p.2,x))
      (tailFilter ×ˢ 𝓝 t) (𝓝 (continuum A g u (t,x))) := by
  have E0 : out u (t,x) ∈ Ω := hi (U.in_range (Ioo_subset_Icc_self ht) x)
  have V : Tendsto (fun p : ℕ × ℝ => evalGrid u p.1 (p.2,x))
      (tailFilter ×ˢ 𝓝 t) (𝓝 (out u (t,x))) := U.time [] t ht x
  apply Tendsto.add ((P.smoothg.continuousOn.continuousAt (P.domain.mem_nhds E0)).tendsto.comp V)
  apply tendsto_finsetSum
  intro i _
  rw [← principalCLM_apply P E0]
  have C := ((principalCLM_smooth P i).continuousOn.continuousAt
    (P.domain.mem_nhds E0)).tendsto.comp V
  have a : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ((a.tendsto _).comp (C.prodMk_nhds (U.center_time i ht x))).congr' ?_
  filter_upwards [tendsto_snd.eventually (isOpen_Ioo.eventually_mem ht)] with p hp
  exact principalCLM_apply P (hi (U.values p.1 p.2 (Ioo_subset_Icc_self hp) (pick p.1 x))) i _

theorem Grids.rate_eq (U : Grids r K A g d u) (P : Symmetrized Ω H A g) (hi : K ⊆ Ω)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) (x : Spatial) :
    out (rate A g u) (t,x) = continuum A g u (t,x) := by
  apply tendsto_nhds_unique (U.speeds.point (Ioo_subset_Icc_self ht) x)
  exact (U.rate_limit P hi ht x).comp (tendsto_id.prodMk (tendsto_const_nhds (x:=t)))

theorem Grids.rate_time (U : Grids r K A g d u) (P : Symmetrized Ω H A g) (hi : K ⊆ Ω) :
    TimeLimit r (rate A g u) := by
  intro t ht x
  rw [U.rate_eq P hi ht x]
  exact U.rate_limit P hi ht x

end EMKG.Full.Geometry.Charged.Jets.Torus
