import StagePower
import Symplectic

/-! Continuity of the canonical field on a fixed grid. All derivatives here
are in the phase variables. Mesh width and charge are fixed scalars, so
the proof makes no claim of continuity in either parameter at zero. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Relative
open Repair.Midpoint.Gauge
open Physical (cd_q cd_inv cd_vol cd_N cd_shift gravity_contDiffAt)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {G : Type} [Fintype G]

private theorem dot_cd {p q : Phase G → Repair.Midpoint.Plane} {z : Phase G}
    (hp : ContDiffAt ℝ 2 p z) (hq : ContDiffAt ℝ 2 q z) :
    ContDiffAt ℝ 2 (fun y => dot (p y) (q y)) z :=
  (hp.fst.mul hq.fst).add (hp.snd.mul hq.snd)

/-- Keep the raw fixed-grid readouts. Their denominators involving h and e
are constant along every phase variation. -/
private theorem oriented_cd (T : Shifts G) (h κ e μ : ℝ) (σ : Bool) (x : G) (z : Phase G)
    (hd : 0 < (Physical.q (z.1.1 x)).det) :
    ContDiffAt ℝ 2 (fun y : Phase G =>
      orientedDensity T h e (background T h κ μ y.1) σ y.2 x) z := by
  have hid : ContDiffAt ℝ 2 (fun y : Phase G => y) z := contDiffAt_id
  have hx := contDiffAt_pi.mp hid.fst.fst x
  have hv := cd_vol hx hd
  have hi := cd_inv hx hd
  have hpos : 0 < Physical.vol (z.1.1 x) := Real.sqrt_pos.mpr hd
  have hp := contDiffAt_pi.mp hid.snd.snd.snd x
  have hφ := contDiffAt_pi.mp hid.snd.fst.snd x
  have hE (i : Fin 3) : ContDiffAt ℝ 2 (fun y : Phase G => edge T σ y.2.2.1 i x) z := by
    cases σ <;> simp only [edge, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hw (i : Fin 3) : ContDiffAt ℝ 2 (fun y : Phase G => covariant T h e σ y.2 i x) z := by
    cases σ <;> simp only [covariant, rotate, edge, Bool.false_eq_true, if_false, if_true] <;>
      fun_prop
  have hB (i j : Fin 3) : ContDiffAt ℝ 2
      (fun y : Phase G => magnetic T h e σ y.2.1.1 i j x) z := by
    cases σ <;> simp only [magnetic, rawCurl, edge, Bool.false_eq_true, if_false, if_true,
      div_eq_mul_inv] <;> fun_prop
  unfold orientedDensity
  dsimp only [background]
  refine ContDiffAt.add ((cd_N hx).mul ?_) ?_
  · refine ContDiffAt.add (ContDiffAt.add ?_ ((hv.div_const _).mul ?_)) ((hv.div_const _).mul ?_)
    · refine ContDiffAt.div (ContDiffAt.add ?_ (dot_cd hp hp))
        (contDiffAt_const.mul hv) (mul_ne_zero (by norm_num) hpos.ne')
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ((cd_q hx i j).mul (hE i)).mul (hE j)
    · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
          (((hi i k).mul (hi j l)).mul (hB i j)).mul (hB k l)
    · refine ContDiffAt.add ?_ (contDiffAt_const.mul (dot_cd hφ hφ))
      exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (hi i j).mul (dot_cd (hw i) (hw j))
  · refine ContDiffAt.sum fun i _ => (cd_shift hx i).mul (ContDiffAt.add ?_ (dot_cd hp (hw i)))
    exact ContDiffAt.sum fun j _ => (hE j).mul (hB i j)

/-- Twice differentiable in all phase variables jointly, including the
background metric in the matter Hamiltonian. -/
theorem hamiltonian_cd (T : Shifts G) (h κ e μ : ℝ) (U : Region) (z : Phase G)
    (hz : Inside T h U z) : ContDiffAt ℝ 2 (H T h κ e μ) z := by
  have good (x : G) : 0 < (Physical.q (z.1.1 x)).det ∧ 0 < Physical.N (z.1.1 x) := by
    have d := U.hs _ (hz x)
    rw [slots_eq] at d
    exact d
  have hid : ContDiffAt ℝ 2 (fun y : Phase G => y) z := contDiffAt_id
  have hg (x : G) : ContDiffAt ℝ 2
      (fun y : Phase G => Physical.gravity κ (y.1.1 x) (y.1.2 x)
        (observeG T h x y.1).2.2.1 (observeG T h x y.1).2.2.2) z := by
    have hc : ContDiffAt ℝ 2 (fun y : Phase G => observeG T h x y.1) z :=
      (bounded (observeG T h x)).contDiff.contDiffAt.comp z hid.fst
    exact gravity_contDiffAt κ hc.fst hc.snd.fst hc.snd.snd.fst hc.snd.snd.snd
      (good x).1 (good x).2
  unfold H hamiltonian
  exact (ContDiffAt.sum (fun i _ => hg i)).add (contDiffAt_const.mul
    (ContDiffAt.sum fun i _ => ((oriented_cd T h κ e μ true i z (good i).1).add
      (oriented_cd T h κ e μ false i z (good i).1)).div_const 2))

/-- The symplectic inverse converts the full differential into a continuous
canonical field on the set of admissible states of this finite grid. -/
theorem field_exists (T : Shifts G) (h κ e μ : ℝ) (U : Region) :
    ∃ V : Phase G → Phase G, ContinuousOn V {z | Inside T h U z} ∧
      ∀ z, Inside T h U z → Canonical (H T h κ e μ) omega z (V z) := by
  refine ⟨fun z => raiseOmega (fderiv ℝ (H T h κ e μ) z), ?_, ?_⟩
  · intro z hz
    have hc : ContDiffAt ℝ 1 (fderiv ℝ (H T h κ e μ)) z :=
      (hamiltonian_cd T h κ e μ U z hz).fderiv_right (by norm_num)
    exact ((raiseOmega (G := G)).continuous.continuousAt.comp hc.continuousAt).continuousWithinAt
  · intro z hz w
    rw [omega_raise]
    have hw : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
      simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
    exact ((hamiltonian_cd T h κ e μ U z hz).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hw (by simp)

#print axioms hamiltonian_cd
#print axioms field_exists
end EMKG.Full.PositiveStep
