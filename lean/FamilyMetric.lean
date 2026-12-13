import UniformFamily

/-! Spectral estimates for inverse metric entries, volume and reciprocal volume
as a family of functions controlled by one parameter difference. -/
noncomputable section
namespace EMKG.Uniform.Series
open EMKG.Full EMKG.Physical
open scoped Matrix.Norms.Operator
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {s : ℕ} {C A r D : ℝ} {X Y : Spatial → V} {z w : Freq → Raw}

private theorem matrix_component (M : MatC) (i j : Fin 3) : ‖M i j‖ ≤ ‖M‖ := by
  change ‖M i j‖₊ ≤ ‖M‖₊
  rw [Matrix.linfty_opNNNorm_def]
  exact (Finset.single_le_sum (f:=fun k => ‖M i k‖₊) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans (Finset.le_sup (f:=fun a => ∑ b, ‖M a b‖₊) (Finset.mem_univ i))

private theorem cap_component {u : Freq → MatC} (h : Cap s u A) (i j : Fin 3) :
    Cap s (fun n => u n i j) A := by
  refine ⟨h.1,fun Ω => le_trans ?_ (h.2 Ω)⟩
  refine Finset.sum_le_sum fun n _ => ?_
  have hw : 0 ≤ wt s n := by unfold wt; positivity
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (matrix_component _ i j) hw) 2

private theorem inverse_component {u : Freq → MatC} (m : Moment C) (hs : 4 ≤ s)
    (h : Cap s u A) (e : InverseRep X u) (i j : Fin 3) (x : Spatial) :
    synth (fun n => u n i j) x = (EMKG.Physical.inv (X x) i j : ℂ) := by
  let L : MatC →ₗ[ℂ] ℂ := { toFun := fun M => M i j, map_add' := by intros; rfl,
                            map_smul' := by intros; rfl }
  let P := L.mkContinuous 1 (fun M => (matrix_component M i j).trans_eq (one_mul _).symm)
  rw [← (e x).2 i j]
  change _ = P (synth u x)
  unfold synth
  rw [P.map_tsum (h.absolute m hs x).1.of_norm]
  rfl

theorem inverse_entry_pair (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    (ex : RawRep X z) (ey : RawRep Y w) (h : Cap s z r) (h' : Cap s w r)
    (dh : Cap s (z-w) D) (small : gain C s*(3*r) < 1) (i j : Fin 3) :
    Twin s (fun x => (EMKG.Physical.inv (X x) i j:ℂ)) (fun x => (EMKG.Physical.inv (Y x) i j:ℂ))
      (1/(1-gain C s*(3*r))) (gain C s * (3*D) / (1-gain C s*(3*r))^2) := by
  obtain ⟨u,v,eu,ev,hu,hv,hd⟩ := physical_inverse m hc hs ex ey h h' dh small
  exact ⟨fun n => u n i j,fun n => v n i j,inverse_component m hs hu eu i j,
    inverse_component m hs hv ev i j,cap_component hu i j,cap_component hv i j,
    cap_component hd i j⟩

private theorem scalar_inv_eq {a u : Freq → ℂ} {f : Spatial → ℝ}
    (ea : ∀ x, synth a x = (f x:ℂ)-1)
    (eu : ∀ x, (1 - synth (-a) x) * synth u x = 1 ∧ synth u x * (1 - synth (-a) x) = 1)
    (x : Spatial) : synth u x = ((f x)⁻¹:ℝ) := by
  have neg : synth (-a) x = -synth a x := by simp [synth,tsum_neg]
  have hi := (eu x).2
  rw [neg,ea,sub_neg_eq_add,add_sub_cancel] at hi
  rw [Complex.ofReal_inv]
  exact (mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one hi)).mp hi

theorem reciprocal_pair {f g : Spatial → ℝ} (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    (h : Twin s (fun x => (f x:ℂ)-1) (fun x => (g x:ℂ)-1) r D)
    (small : gain C s*r < 1) :
    Twin s (fun x => (((f x)⁻¹:ℝ):ℂ)) (fun x => (((g x)⁻¹:ℝ):ℂ))
      (1/(1-gain C s*r)) (gain C s * D / (1-gain C s*r)^2) := by
  obtain ⟨a,d,ea,ed,ha,hd,hδ⟩ := h
  have neg : Cap s (-a - -d) D := by rw [show -a - -d = -(a-d) by abel]; exact hδ.neg
  obtain ⟨u,v,eu,ev,hu,hv,hd⟩ := pointwise_pair m hc hs ha.neg hd.neg neg small
  exact ⟨u,v,scalar_inv_eq ea eu,scalar_inv_eq ed ev,hu,hv,hd⟩

#print axioms inverse_entry_pair
#print axioms reciprocal_pair

theorem volume_small_implies_inverse_small (hg : 0 ≤ A) (hr : 0 ≤ r)
    (tiny : A*(6*tripleR A r) < 1/2) : A*(3*r) < 1 := by
  have cmp : 3*r ≤ 6*tripleR A r := by
    rw [(triple_bounds A r 0).1]
    linarith only [hr,show 0 ≤ 3*A*r^2 by positivity,show 0 ≤ A^2*r^3 by positivity]
  exact ((mul_le_mul_of_nonneg_left cmp hg).trans_lt tiny).trans (by norm_num)

private theorem variation_factor (G R D t : ℝ) :
    6*tripleD G R (D*t) = (6*tripleD G R D)*t := by
  rw [(triple_bounds G R (D*t)).2,(triple_bounds G R D).2]
  ring

#print axioms volume_small_implies_inverse_small

/-- The constants for each entry, the volume and the reciprocal volume
are chosen before the two family indices. The volume smallness hypothesis
already implies the inverse smallness hypothesis. -/
theorem metric_controlled {ι : Type} {δ : ι → ι → ℝ} {X : ι → Spatial → V} {z : ι → Freq → Raw}
    (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s) (hr : 0 ≤ r) (hd : 0 ≤ D)
    (ex : ∀ t, RawRep (X t) (z t)) (h : ∀ t, Cap s (z t) r)
    (dh : ∀ t u, Cap s (z t-z u) (D*δ t u)) (small : gain C s*(3*r) < 1)
    (tiny : gain C s*(6*tripleR (gain C s) r) < 1/2) :
    (∀ i j, Controlled s δ (fun t x => EMKG.Physical.inv (X t x) i j)) ∧
    Controlled s δ (fun t x => vol (X t x)) ∧
    Controlled s δ (fun t x => (vol (X t x))⁻¹) := by
  let G := gain C s
  let R := 6*tripleR G r
  let E := 6*tripleD G r D
  have hg : 0 ≤ G := gain_nonneg hc _
  have hR : 0 ≤ R := by unfold R; rw [(triple_bounds G r D).1]; positivity
  have hE : 0 ≤ E := by unfold E; rw [(triple_bounds G r D).2]; positivity
  have pair (t u : ι) : Twin s (fun x => (vol (X t x):ℂ)-1) (fun x => (vol (X u x):ℂ)-1)
      R (E*δ t u) := by
    have H := volume_pair m hc hs (ex t) (ex u) (h t) (h u) (dh t u) tiny
    rw [variation_factor] at H
    exact H
  refine ⟨fun i j => ?_,Controlled.centered hR hE pair hs,?_⟩
  · have hp : 0 < 1-G*(3*r) := sub_pos.mpr small
    refine Controlled.of_twin (A:=1/(1-G*(3*r))) (D:=G*(3*D)/(1-G*(3*r))^2)
      (by positivity) (by positivity) (fun t u => ?_)
    rw [show G*(3*D)/(1-G*(3*r))^2 * δ t u = G*(3*(D*δ t u))/(1-G*(3*r))^2 by ring]
    exact inverse_entry_pair m hc hs (ex t) (ex u) (h t) (h u) (dh t u) small i j
  · have hp : G*R < 1 := tiny.trans (by norm_num)
    have hpos : 0 < 1-G*R := sub_pos.mpr hp
    refine Controlled.of_twin (A:=1/(1-G*R)) (D:=G*E/(1-G*R)^2)
      (by positivity) (by positivity) (fun t u => ?_)
    rw [show G*E/(1-G*R)^2 * δ t u = G*(E*δ t u)/(1-G*R)^2 by ring]
    exact reciprocal_pair (f:=fun x => vol (X t x)) (g:=fun x => vol (X u x)) m hc hs (pair t u) hp

#print axioms metric_controlled

end EMKG.Uniform.Series
