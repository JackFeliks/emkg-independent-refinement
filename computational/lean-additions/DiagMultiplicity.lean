import DiagLift
import RootPair
import RootFourth
import RootSmall

/-! Multiple admissible full-lattice updates with identical data and step
size. The displayed intervals measure the *endpoint* lapse. Bounds are
pointwise in step size and do not assume a choice of continuous roots. -/
noncomputable section
namespace EMKG.Branch
open EMKG.Full EMKG.Full.Geometry EMKG.Full.Geometry.Charged
open Physical EMKG.Full.Algebra
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576

def LatticeRoot (n : ℕ) (k l u : ℝ) (y : Phase (Grid n)) : Prop :=
  PositiveStep.Update (moves n) (spacing n) 3 1 (1/2) k (ExactTest.lattice n 0 0) y ∧
  (∀ z, (site y z).1.1 ∈ admissibleConfigs) ∧
  (∀ z, Physical.N (site y z).1.1 ∈ Set.Ioo l u)

theorem LatticeRoot.ne {n : ℕ} {k a b c d : ℝ} {y z : Phase (Grid n)}
    (hy : LatticeRoot n k a b y) (hz : LatticeRoot n k c d z) (gap : b ≤ c) :
    y ≠ z := by
  rintro rfl
  exact not_lt_of_ge gap (lt_trans (hz.2.2 0).1 (hy.2.2 0).2)

theorem lattice_bounds (n : ℕ) {k N b l u : ℝ} (hk : 0 < k) (hn : 1/2 < N)
    (hl : -1 < b) (hu : b < 1) (h : Iso k N b) (lo : l < 2*N - 1) (hi : 2*N - 1 < u) :
    ∃ y, LatticeRoot n k l u y := by
  obtain ⟨y,hupdate,hN,hadm⟩ := iso_update_admissible n hk hn hl hu h
  refine ⟨y,hupdate,hadm,?_⟩
  intro z
  rw [hN]
  exact ⟨lo,hi⟩

theorem two_updates (n : ℕ) :
    ∃ y z, LatticeRoot n (3/8) 0 (1/3) y ∧
      LatticeRoot n (3/8) (29/3) 17 z ∧ y ≠ z := by
  obtain ⟨⟨N,b,p,u,l,r,h⟩,⟨M,c,v,w,t,s,g⟩⟩ := two_roots
  obtain ⟨y,hy⟩ := lattice_bounds (l := 0) (u := 1/3) n (by norm_num)
    p l r h (by linarith) (by linarith)
  obtain ⟨z,hz⟩ := lattice_bounds (l := 29/3) (u := 17) n (by norm_num)
    (by linarith) t s g (by linarith) (by linarith)
  exact ⟨y,z,hy,hz,hy.ne hz (by norm_num)⟩

theorem four_updates (n : ℕ) {k : ℝ} (hk : 0 < k) (hle : k ≤ 1/100) :
    ∃ w x y z, LatticeRoot n k (6/25) (1/4) w ∧
      LatticeRoot n k 1 (1+4*k) x ∧
      LatticeRoot n k (2/k-1) (4/k-1) y ∧
      LatticeRoot n k (4/k-1) (6/k-1) z ∧
      w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨A,a,ha,ha',ba,ba',ra⟩ := fourth_root hk (by linarith)
  obtain ⟨B,b,hb,hb',bb,bb',rb⟩ := small_root hk hle
  obtain ⟨⟨C,c,hc,hc',bc,bc',rc⟩,⟨D,d,hd,hd',bd,bd',rd⟩⟩ := remote_roots hk hle
  have large : 100 ≤ 1/k := (le_div_iff₀ hk).mpr (by linarith)
  have e₂ : 2/k = 2*(1/k) := by ring
  have e₃ : 3/k = 3*(1/k) := by ring
  have e₄ : 4/k = 4*(1/k) := by ring
  have e₆ : 6/k = 6*(1/k) := by ring
  obtain ⟨w,hw⟩ := lattice_bounds (l := 6/25) (u := 1/4) n hk
    (by linarith only [ha]) (by linarith only [ba]) ba' ra
    (by linarith only [ha]) (by linarith only [ha'])
  obtain ⟨x,hx⟩ := lattice_bounds (l := 1) (u := 1+4*k) n hk
    (by linarith only [hb]) (by linarith only [bb]) (by linarith only [bb',hle]) rb
    (by linarith only [hb]) (by linarith only [hb'])
  obtain ⟨y,hy⟩ := lattice_bounds (l := 2/k-1) (u := 4/k-1) n hk
    (by linarith only [hc,large]) (by linarith only [bc]) bc' rc
    (by linarith only [hc,e₂]) (by linarith only [hc',e₂,e₄])
  obtain ⟨z,hz⟩ := lattice_bounds (l := 4/k-1) (u := 6/k-1) n hk
    (by linarith only [hd,large,e₂]) (by linarith only [bd]) bd' rd
    (by linarith only [hd,e₂,e₄]) (by linarith only [hd',e₃,e₆])
  exact ⟨w,x,y,z,hw,hx,hy,hz,hw.ne hx (by norm_num),
    hw.ne hy (by linarith only [large,e₂]), hw.ne hz (by linarith only [large,e₄]),
    hx.ne hy (by linarith only [large,e₂,hle]), hx.ne hz (by linarith only [large,e₄,hle]),
    hy.ne hz le_rfl⟩

end EMKG.Branch
