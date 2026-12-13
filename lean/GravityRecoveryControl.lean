import GravityFluxControl

/-! Spectral reconstruction on arbitrary gravitational inputs. Divide
the repair form by the diagonal wave speed before estimating its
coefficients. The inverse-metric entry cancels exactly, including for
oblique metrics. No reciprocal of a selected inverse-metric entry is
needed. -/
noncomputable section
namespace EMKG.Uniform.Series
open Full Physical Full.GravitySymbol
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {X U W : ι → Spatial → V}
  {a b : ι → Spatial → Input} {j : ι → Spatial → OJet}

def normalizedRepair (κ : ℝ) (p u : V) :=
  ((N p)⁻¹)^2 * (vol p / (2*κ)) *
    (N p * ((∑ j, ∑ k, L p u j k * L p u k j) / 2 -
      (∑ j, L p u j j)^2 / 4) - (∑ j, L p u j j) * N u +
      (N u ^ 2 - ∑ j, ∑ k, q p j k * shift u j * shift u k) / N p)

theorem normalizedRepair_eq (κ : ℝ) (p u : V) (hp : (q p).PosDef) (i : I) :
    ((wave κ).c i i p)⁻¹ * repair κ p (Pi.single i u) = normalizedRepair κ p u := by
  unfold repair
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    have hi : Physical.inv p i i ≠ 0 := (hp.inv.diag_pos (i := i)).ne'
    have cancel (n c v r d : ℝ) (hr : r ≠ 0) :
        (n^2*r)⁻¹ * (v*r/c*d) = (n⁻¹)^2 * (v/c) * d := by
      rw [mul_inv_rev,← inv_pow]
      calc
        _ = (r⁻¹ * r) * ((n⁻¹)^2 * (v/c) * d) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hr,one_mul]
    exact cancel _ _ _ _ _ hi
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp [L,q,N,shift]
  · simp

private theorem repair_slot (κ : ℝ) (p v : V) (i : I) :
    fibreDensity κ p (inZ i v) = repair κ p (Pi.single i v) := by
  have hz := gravity_rescale 0 0 1 κ p 0 0 (Pi.single i v)
  simp only [one_smul,zero_smul,one_pow,zero_pow (by decide : 2 ≠ 0),
    one_mul,zero_mul,zero_add] at hz
  exact hz

theorem normalizedRepair_pair (κ : ℝ) (p u v : V) (hp : (q p).PosDef) (hn : 0 < N p) (i : I) :
    inner ℝ u (((wave κ).c i i p)⁻¹ • (coeff κ).C i p v) =
      normalizedRepair κ p (u+v) - normalizedRepair κ p u - normalizedRepair κ p v := by
  rw [real_inner_smul_right]
  change _ * inner ℝ u (block (inZ i) (inZ i) (fibreHessian κ p) v) = _
  rw [inner_block,hessian_polarization κ p hp.det_pos hn,← map_add]
  simp only [repair_slot,mul_sub,normalizedRepair_eq κ p _ hp i]

theorem GravityFamily.normalized (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (hn : Controlled s δ (fun t x => (N (X t x))⁻¹)) (hu : GVector s δ U) :
    Controlled s δ (fun t x => normalizedRepair κ (X t x) (U t x)) := by
  have hL (i k : I) : Controlled s δ (fun t x => L (X t x) (U t x) i k) :=
    .sum (fun a => (h.inverse i a).mul (q_control (X:=U) hu hs a k) hs) hs
  have tr := Controlled.sum (fun i => hL i i) hs
  have sq := Controlled.sum (fun i => Controlled.sum
    (fun k => (hL i k).mul (hL k i) hs) hs) hs
  have hN := N_control (X:=X) h.config
  have hw := N_control (X:=U) hu
  have hb := shift_control (X:=U) hu
  have hq := q_control (X:=X) h.config hs
  have h1 := (hN.mul ((sq.div_const 2 hs).sub ((tr.pow 2 hs).div_const 4 hs) hs) hs).sub
    (tr.mul hw hs) hs
  have h2 := Controlled.sum (fun i => Controlled.sum
    (fun k => ((hq i k).mul (hb i) hs).mul (hb k) hs) hs) hs
  have h3 := ((hw.pow 2 hs).sub h2 hs).div_recip hn hs
  exact ((hn.pow 2 hs).mul (h.volume.div_const (2*κ) hs) hs).mul (h1.add h3 hs) hs

theorem GravityFamily.inverseKinetic (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (hn : Controlled s δ (fun t x => (N (X t x))⁻¹)) (hu : GVector s δ U) (i : I) :
    GVector s δ (fun t x => ((wave κ).c i i (X t x))⁻¹ • (coeff κ).C i (X t x) (U t x)) := by
  apply GVector.of_test
  intro v
  simp_rw [normalizedRepair_pair κ (X _ _) v _ (h.metric _ _) (h.lapse _ _) i]
  exact ((h.normalized κ hs hn ((GVector.const v).add hu hs)).sub
    (h.normalized κ hs hn (.const v)) hs).sub (h.normalized κ hs hn hu) hs

theorem GravityFamily.repair (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (hn : Controlled s δ (fun t x => (N (X t x))⁻¹)) (hu : GVector s δ U) (i : I) :
    GVector s δ (fun t x => (coeff κ).C i (X t x) (U t x)) := by
  have c := (h.inverseKinetic κ hs hn hu i).smul (h.speed κ hs i i) hs
  simp_rw [smul_inv_smul₀ (diagonal_speed_pos κ (X _ _) (h.metric _ _) (h.lapse _ _) i).ne'] at c
  exact c

theorem GravityFamily.restore (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (hn : Controlled s δ (fun t x => (N (X t x))⁻¹)) (ha : GInput s δ a) :
    GInput s δ (fun t x => GravitySymbol.restore κ (X t x) (a t x)) :=
  ⟨h.inverseKinetic κ hs hn (ha.fst.sub (h.gaugeSum κ hs ha) hs) 0,ha.snd⟩

theorem GravityFamily.principal (h : GravityFamily s δ X) (κ : ℝ) (hs : 4 ≤ s)
    (hn : Controlled s δ (fun t x => (N (X t x))⁻¹)) (ξ : I → ℝ) (ha : GInput s δ a) :
    GInput s δ (fun t x => GravitySymbol.principal κ (X t x) ξ (a t x)) :=
  h.restore κ hs hn (h.ray κ hs ξ (h.change κ hs ha))

theorem gravity_principal_control (κ : ℝ) (hs : 4 ≤ s) (h : JetFamily s δ j)
    (g : MetricFamily s δ j) (hp : ∀ t x, (q (j t x).1.1).PosDef)
    (hn : ∀ t x, 0 < N (j t x).1.1) (hr : Controlled s δ (fun t x => (N (j t x).1.1)⁻¹))
    (ξ : I → ℝ) (u : Input) :
    GInput s δ (fun t x => GravitySymbol.principal κ (j t x).1.1 ξ u) :=
  (GravityFamily.ofJet h g hp hn).principal κ hs hr ξ (.const u)

#print axioms normalizedRepair_eq
#print axioms normalizedRepair_pair
#print axioms GravityFamily.normalized
#print axioms GravityFamily.inverseKinetic
#print axioms GravityFamily.repair
#print axioms GravityFamily.restore
#print axioms GravityFamily.principal
#print axioms gravity_principal_control
end EMKG.Uniform.Series
