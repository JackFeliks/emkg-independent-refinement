import GaussInitialization

/-! Local Gauss projection at a unit scalar field. Only the canonical
scalar momentum changes, in the direction perpendicular to the scalar. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Filter Set Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Topology
set_option maxHeartbeats 1800000
variable {n : ℕ}

def rawGauss (e : ℝ) (b : Phase (Grid n)) (x : Grid n) : ℝ :=
  Repair.Midpoint.Gauge.density (moves n) (spacing n) e b.2 x

def pStep (r : ℝ) (φ : Plane) : Plane := (r*φ.2,-(r*φ.1))

def projected (e : ℝ) (b : Phase (Grid n)) : Phase (Grid n) :=
  (b.1, b.2.1, b.2.2.1, fun x => b.2.2.2 x + pStep (rawGauss e b x/e) (b.2.1.2 x))

theorem corrected_component (e : ℝ) (b : Phase (Grid n)) (x : Grid n) (h : b.2.1.2 x=(1,0)) :
    (projected e b).2.2.2 x = ((b.2.2.2 x).1,(b.2.2.2 x).2 - rawGauss e b x/e) := by
  ext <;> simp [projected,h,pStep,sub_eq_add_neg]

theorem projected_fixed (e : ℝ) (b : Phase (Grid n)) :
    (projected e b).1=b.1 ∧ (projected e b).2.1=b.2.1 ∧ (projected e b).2.2.1=b.2.2.1 ∧
    ∀ x, dot ((projected e b).2.2.2 x) (b.2.1.2 x) = dot (b.2.2.2 x) (b.2.1.2 x) := by
  refine ⟨rfl,rfl,rfl,fun x => ?_⟩
  simp only [projected,pStep,dot,Prod.fst_add,Prod.snd_add]
  ring

theorem projected_gauss {e : ℝ} (he : e≠0) (b : Phase (Grid n)) (x : Grid n)
    (hu : dot (b.2.1.2 x) (b.2.1.2 x)=1) : rawGauss e (projected e b) x = 0 := by
  have D : rawGauss e (projected e b) x = rawGauss e b x -
      e*(rawGauss e b x/e)*dot (b.2.1.2 x) (b.2.1.2 x) := by
    rw [rawGauss,sample_density]
    simp only [projected,rawGauss,sample_density,pStep,dot,Prod.fst_add,Prod.snd_add,
      Repair.Projection.charge]
    ring
  rw [D,hu]
  field_simp
  ring

theorem projected_difference (e : ℝ) (b : Phase (Grid n)) :
    projected e b - b = (0,0,0,fun x => pStep (rawGauss e b x/e) (b.2.1.2 x)) := by
  refine Prod.ext (sub_self b.1) (Prod.ext (sub_self b.2.1) (Prod.ext (sub_self b.2.2.1) ?_))
  funext x
  exact add_sub_cancel_left _ _

theorem momentum_jet (q : Grid n → Plane) (x : Grid n) :
    ‖J (moves n) (spacing n) x (0,0,0,q)‖ = ‖q x‖ := by
  change ‖((0:ℝ), observeG (moves n) (spacing n) x 0,
    MatterLift.extract (moves n) (spacing n) x (0,0,q))‖ = _
  have K (s : Bool) : MatterLift.signed (moves n) (spacing n) s x (0,0,q) = 0 := by
    ext <;> simp [MatterLift.signed,rawCurl,edge]
  rw [map_zero]
  change ‖((0:ℝ), (0:Physical.GJet), ((0:Plane),q x),
    MatterLift.signed (moves n) (spacing n) true x (0,0,q),
    MatterLift.signed (moves n) (spacing n) false x (0,0,q))‖ = _
  rw [K,K]
  simp [Prod.norm_def]

theorem projected_jet (e : ℝ) (b : Phase (Grid n)) (x : Grid n)
    (hu : dot (b.2.1.2 x) (b.2.1.2 x)=1) :
    ‖J (moves n) (spacing n) x (projected e b-b)‖ ≤ |rawGauss e b x/e| := by
  rw [projected_difference,momentum_jet]
  let r := rawGauss e b x/e
  let φ := b.2.1.2 x
  have eq : (r*φ.2)^2 + (-(r*φ.1))^2 = r^2 := by
    change dot φ φ=1 at hu
    unfold dot at hu
    linear_combination r^2*hu
  apply norm_prod_le_iff.mpr
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  constructor
  · apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans eq.le
  · apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans eq.le

theorem projected_defect (e C : ℝ) (b : Phase (Grid n))
    (h : ∀ x, ‖J (moves n) (spacing n) x (projected e b-b)‖ ≤ C * spacing n^2) :
    defectSq (moves n) (spacing n) (projected e b-b) / Fintype.card (Grid n) ≤ C^2 * spacing n^4 := by
  rw [div_le_iff₀ (by positivity : 0 < (Fintype.card (Grid n):ℝ))]
  have L (x : Grid n) := pow_le_pow_left₀ (norm_nonneg _) (h x) 2
  refine (sum_le_sum (s:=univ) (fun x _ => L x)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms projected_gauss
#print axioms projected_defect
end EMKG.Full.Geometry.Charged
