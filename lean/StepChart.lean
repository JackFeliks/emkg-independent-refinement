import StepHeld
import ProfileGeometry

/-! Compact enlargement permits the ODE comparison beyond the original
closed region. The enlargement is used for one fixed grid at a time. -/
noncomputable section
namespace EMKG.Full.Step
open Set Filter Relative
open scoped NNReal ContDiff Topology Real
open Repair.Midpoint (mid)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576

open Repair.Midpoint.Gauge (Shifts)
open Physical (q N)
variable {G : Type} [Fintype G] {T : Shifts G} {h κ e μ τ k : ℝ} {U V : Region}
variable {u : ℝ → Phase G} {y : ℕ → Phase G}

open Metric

theorem domain_open : IsOpen {j : Jet | Domain j} := by
  let X := fun j : Jet => j.2.1.1
  have hx (j : Jet) : ContDiffAt ℝ 1 X j := contDiffAt_id.snd.fst.fst
  have hd : Continuous (fun j => (q (X j)).det) :=
    continuous_iff_continuousAt.mpr fun j =>
      (Physical.cd_det (M:=fun t => q (X t)) (Physical.cd_q (hx j))).continuousAt
  have hn : Continuous (fun j => N (X j)) :=
    continuous_iff_continuousAt.mpr fun j => (Physical.cd_N (hx j)).continuousAt
  exact (isOpen_lt continuous_const hd).inter (isOpen_lt continuous_const hn)

theorem enlarge (U : Region) :
    ∃ (V : Region) (δ : ℝ), 0 < δ ∧
      ∀ j ∈ U.S, ∀ z : Jet, ‖z-j‖ ≤ δ → z ∈ V.S := by
  obtain ⟨δ,p,S⟩ := U.hc.exists_cthickening_subset_open domain_open (fun j h => U.hs j h)
  have hc : IsCompact (cthickening δ U.S) := U.hc.cthickening
  obtain ⟨R,B⟩ := hc.exists_bound_of_continuousOn (f:=id) continuousOn_id
  let V : Region := ⟨_,hc,U.hv.cthickening δ,fun _ h => S h,|R|,abs_nonneg _,
    fun j h => (B j h).trans (le_abs_self _)⟩
  refine ⟨V,δ,p,fun j hj z hz => ?_⟩
  exact mem_cthickening_of_dist_le z j δ U.S hj (by rwa [dist_eq_norm])

theorem observations (T : Shifts G) (h : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : G, ∀ a b,
      ‖slots (base h) (J T h) a x - slots (base h) (J T h) b x‖ ≤ M*‖a-b‖ := by
  let M := 1 + ∑ x, ‖J T h x‖
  refine ⟨M,by unfold M; positivity,?_⟩
  intro x a b
  rw [slots,slots,add_sub_add_left_eq_sub,← map_sub]
  have C : ‖J T h x‖ ≤ M :=
    (Finset.single_le_sum (f:=fun i => ‖J T h i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ x)).trans (le_add_of_nonneg_left zero_le_one)
  exact ((J T h x).le_opNorm _).trans (mul_le_mul_of_nonneg_right C (norm_nonneg _))

def Close (T : Shifts G) (h κ e μ ε : ℝ) (a b : Phase G) : Prop :=
  (∀ x : G, ‖slots (base h) (J T h) a x - slots (base h) (J T h) b x‖ ≤ ε) ∧
    |H T h κ e μ a - H T h κ e μ b| ≤ ε

theorem density_bound (V : Region) (κ e μ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ j ∈ V.S, ∀ z ∈ V.S,
      |density κ e μ j - density κ e μ z| ≤ L*‖j-z‖ := by
  have g : ContDiffOn ℝ 3 (density κ e μ) V.S :=
    fun j hj => (smooth κ e μ j (V.hs j hj)).contDiffWithinAt
  obtain ⟨L,hL⟩ := g.exists_lipschitzOnWith (by norm_num) V.hv V.hc
  refine ⟨L,L.coe_nonneg,fun j hj z hz => ?_⟩
  simpa only [Real.norm_eq_abs] using lipschitzOnWith_iff_norm_sub_le.mp hL hj hz

theorem translate (T : Shifts G) (κ μ : ℝ) (U : Region) (hh : h ≠ 0) (he : e ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Region) (r : ℝ), 0 < r ∧
      ∀ b : Phase G, Inside T h U b → ∀ a, ‖a-b‖ ≤ r →
        Inside T h V a ∧ Close T h κ e μ ε a b := by
  obtain ⟨V,δ,p,S⟩ := enlarge U
  obtain ⟨M,m,D⟩ := observations T h
  obtain ⟨L,l,W⟩ := density_bound V κ e μ
  let R := Fintype.card G * L + 1
  have pR : 0 < R := by unfold R; positivity
  let d := min δ (ε/R)
  have pd : 0 < d := lt_min p (by positivity)
  have le : R*d ≤ ε := (mul_comm R d).trans_le ((le_div_iff₀ pR).mp (min_le_right _ _))
  have control : (Fintype.card G : ℝ)*(L*d) + d ≤ ε := by
    unfold R at le
    nlinarith only [le]
  have dε : d ≤ ε := (le_add_of_nonneg_left (by positivity)).trans control
  refine ⟨V,d/M,by positivity,?_⟩
  intro b hb a ha
  have A (x) : ‖slots (base h) (J T h) a x - slots (base h) (J T h) b x‖ ≤ d :=
    (D x a b).trans ((mul_comm _ _).trans_le ((le_div_iff₀ m).mp ha))
  have hA : Inside T h V a := fun x => S _ (hb x) _ ((A x).trans (min_le_left _ _))
  have hB : Inside T h V b := fun x => S _ (hb x) _ (by rw [sub_self,norm_zero]; exact p.le)
  refine ⟨hA,fun x => (A x).trans dε,?_⟩
  rw [H_eq T h κ e μ hh he,energy,energy,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun x _ => (W _ (hA x) _ (hB x)).trans (mul_le_mul_of_nonneg_left (A x) l))).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (le_add_of_nonneg_right pd.le).trans control

#print axioms translate
end EMKG.Full.Step
