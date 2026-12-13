import InitialLegendre

noncomputable section
namespace EMKG.Full.Geometry
open Physical Matrix
open scoped ContDiff
set_option maxHeartbeats 1300000

/-- Symmetric matrices use the Hamiltonian's orthonormal off-diagonal coordinates. -/
def packInitial : ((Axis → Axis → ℝ) × ℝ × Spatial) →L[ℝ] V := bounded {
  toFun := fun (p : (Axis → Axis → ℝ) × ℝ × Spatial) => WithLp.toLp 2 ![p.1 0 0,p.1 1 1,p.1 2 2,
    p.1 0 1 * Real.sqrt 2,p.1 0 2 * Real.sqrt 2,p.1 1 2 * Real.sqrt 2,
    p.2.1,p.2.2 0,p.2.2 1,p.2.2 2]
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> first | rfl | apply add_mul
  map_smul' := by
    intro r x
    ext i
    fin_cases i <;> first | rfl | exact (mul_assoc _ _ _ )
}

theorem q_packInitial (g : Mat) (h : g.transpose = g) (l : ℝ) (s : Spatial) :
    q (packInitial (g,l,s)) = g := by
  have E (i j : Axis) : g i j = g j i := congrFun (congrFun h j) i
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;> first
    | exact div_one _
    | exact mul_div_cancel_right₀ _ hs
    | exact (mul_div_cancel_right₀ _ hs).trans (E _ _)

@[simp] theorem N_packInitial (g : Mat) (l : ℝ) (s : Spatial) : N (packInitial (g,l,s)) = l := rfl
@[simp] theorem shift_packInitial (g : Mat) (l : ℝ) (s : Spatial) :
    shift (packInitial (g,l,s)) = s := by funext i; fin_cases i <;> rfl

def initialMomentum (κ : ℝ) (X : V) (k : Mat) : V := packInitial (admPi κ X k,0,0)

theorem initialMomentum_geometric (κ : ℝ) (X : V) (k : Mat) (hk : k.transpose = k) :
    q (initialMomentum κ X k) = admPi κ X k :=
  q_packInitial _ (admPi_symm _ _ hk) _ _

/-- Smoothness for spatially dependent Cauchy data (and parameter families). -/
theorem initialMomentum_smooth {X : SpaceTime → V} {k : SpaceTime → Mat}
    (κ : ℝ) (hX : ContDiff ℝ ∞ X) (hk : ∀ i j, ContDiff ℝ ∞ (fun z => k z i j))
    (hd : ∀ z, 0 < (q (X z)).det) : ContDiff ℝ ∞ (fun z => initialMomentum κ (X z) (k z)) := by
  change ContDiff ℝ ∞ (packInitial ∘ (fun z => (admPi κ (X z) (k z),(0 : ℝ),(0 : Spatial))))
  refine packInitial.contDiff.comp (ContDiff.prodMk ?_ contDiff_const)
  have hi (i j : Axis) : ContDiff ℝ ∞ (fun z => (q (X z))⁻¹ i j) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_inv hX.contDiffAt (hd z) i j
  have hv : ContDiff ℝ ∞ (fun z => vol (X z)) :=
    contDiff_iff_contDiffAt.mpr fun z => cd_vol hX.contDiffAt (hd z)
  have mm {A B : SpaceTime → Mat} (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j))
      (hB : ∀ i j, ContDiff ℝ ∞ (fun z => B z i j)) (i j : Axis) :
      ContDiff ℝ ∞ (fun z => (A z * B z) i j) :=
    by simpa only [Matrix.mul_apply] using (ContDiff.sum (s := Finset.univ) fun m _ => (hA i m).mul (hB m j))
  have tr : ContDiff ℝ ∞ (fun z => (shape (X z) (k z)).trace) :=
    by simpa only [shape,Matrix.trace,Matrix.diag_apply] using
        (ContDiff.sum (s := Finset.univ) fun m _ => mm hk hi m m)
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    (hv.div_const κ).mul ((mm (mm hi hk) hi i j).sub (tr.mul (hi i j)))

theorem data_legendre (κ : ℝ) (X : V) (k : Mat) (hk : k.transpose = k) (hκ : κ ≠ 0)
    (hd : 0 < (q X).det) :
    let P := initialMomentum κ X k
    N P = 0 ∧ shift P = 0 ∧
    (κ / vol X) • (q X * q P * q X - ((q X * q P).trace/2) • q X) = k ∧
    kinetic κ X P = N X * vol X / κ *
      ((shape X k * shape X k).trace - (shape X k).trace^2) := by
  dsimp only
  rw [initialMomentum_geometric _ _ _ hk]
  exact ⟨rfl,shift_packInitial _ _ _,inverse_admPi _ _ _ hκ hd,
    kinetic_admPi _ _ _ _ hκ hd (initialMomentum_geometric _ _ _ hk)⟩

#print axioms data_legendre
end EMKG.Full.Geometry
