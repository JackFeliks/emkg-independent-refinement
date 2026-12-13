import LongitudinalWave

/-! The inverse wave map supplies the metric and shift equations, including
the longitudinal gauge driver and a vanishing second fundamental form. -/
noncomputable section
namespace EMKG.Full.Geometry.Longitudinal.Seed
open Function
open scoped ContDiff
set_option maxHeartbeats 1500000
variable (d : Seed)

private theorem wave_chain (h : ℝ → ℝ) (hh : Differentiable ℝ h)
    {T W : ℝ → ℝ} {a s t : ℝ} (dt : HasDerivAt T s a) (dy : HasDerivAt W t a) :
    HasDerivAt (fun r => (h (W r + T r) + h (W r - T r))/2)
      (((deriv h (W a + T a) + deriv h (W a - T a))/2)*t +
        ((deriv h (W a + T a) - deriv h (W a - T a))/2)*s) a := by
  have E := ((((hh _).hasDerivAt).comp a (dy.fun_add dt)).fun_add
    (((hh _).hasDerivAt).comp a (dy.fun_sub dt))).div_const 2
  apply E.congr_deriv
  ring

private theorem antiwave_chain (h : ℝ → ℝ) (hh : Differentiable ℝ h)
    {T W : ℝ → ℝ} {a s t : ℝ} (dt : HasDerivAt T s a) (dy : HasDerivAt W t a) :
    HasDerivAt (fun r => (h (W r + T r) - h (W r - T r))/2)
      (((deriv h (W a + T a) - deriv h (W a - T a))/2)*t +
        ((deriv h (W a + T a) + deriv h (W a - T a))/2)*s) a := by
  have E := ((((hh _).hasDerivAt).comp a (dy.fun_add dt)).fun_sub
    (((hh _).hasDerivAt).comp a (dy.fun_sub dt))).div_const 2
  apply E.congr_deriv
  ring

private theorem dYt (t x : ℝ) : DifferentiableAt ℝ (fun r => d.Y (r,x)) t :=
  ((d.Y_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t
private theorem dYx (t x : ℝ) : DifferentiableAt ℝ (fun r => d.Y (t,r)) x :=
  ((d.Y_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) x

theorem Y_space (t x : ℝ) : HasDerivAt (fun s => d.Y (t,s)) (d.m (t,x)) x := by
  have DS := d.dYx t x
  have E := wave_chain d.L (d.L_smooth.differentiable (by simp)) (hasDerivAt_const x t) DS.hasDerivAt
  change HasDerivAt (fun s => d.chi (t,d.Y (t,s))) (d.cy t (d.Y (t,x))*deriv (fun s => d.Y (t,s)) x + _*0) x at E
  have point : (fun s => d.chi (t,d.Y (t,s))) = id := funext (d.chi_Y t)
  rw [point,mul_zero,add_zero] at E
  have H := E.unique (hasDerivAt_id x)
  exact DS.hasDerivAt.congr_deriv (eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact H))

theorem Y_time (t x : ℝ) : HasDerivAt (fun s => d.Y (s,x)) (d.m (t,x)*d.b (t,x)) t := by
  have DT := d.dYt t x
  have E := wave_chain d.L (d.L_smooth.differentiable (by simp)) (hasDerivAt_id' t) DT.hasDerivAt
  change HasDerivAt (fun s => d.chi (s,d.Y (s,x))) (d.cy t (d.Y (t,x))*deriv (fun s => d.Y (s,x)) t
    + d.ct t (d.Y (t,x))*1) t at E
  have point : (fun s => d.chi (s,d.Y (s,x))) = fun _ => x := funext fun s => d.chi_Y s x
  rw [point,mul_one] at E
  have H := E.unique (hasDerivAt_const t x)
  apply DT.hasDerivAt.congr_deriv
  change _ = (d.cy t (d.Y (t,x)))⁻¹ * (-d.ct t (d.Y (t,x)))
  field_simp [(d.cy_pos t (d.Y (t,x))).ne']
  linarith

def cc (t y : ℝ) := (deriv (deriv d.L) (y+t)+deriv (deriv d.L) (y-t))/2
def sc (t y : ℝ) := (deriv (deriv d.L) (y+t)-deriv (deriv d.L) (y-t))/2

theorem chi_time (t y : ℝ) : HasDerivAt (fun r => d.chi (r,y)) (d.ct t y) t := by
  have h := wave_chain d.L (d.L_smooth.differentiable (by simp)) (hasDerivAt_id' t) (hasDerivAt_const t y)
  simpa only [ct,chi,mul_zero,zero_add,mul_one] using h

theorem chi_wave (t y : ℝ) :
    HasDerivAt (fun s => d.ct s y) (d.cc t y) t ∧ HasDerivAt (fun s => d.cy t s) (d.cc t y) y := by
  have h := (contDiff_infty_iff_deriv.mp d.L_smooth).2.differentiable (by simp)
  have T := antiwave_chain (deriv d.L) h (hasDerivAt_id' t) (hasDerivAt_const t y)
  have S := wave_chain (deriv d.L) h (hasDerivAt_const y t) (hasDerivAt_id' y)
  exact ⟨by simpa only [ct,cc,mul_zero,zero_add,mul_one] using T,
    by simpa only [cy,cc,mul_zero,add_zero,mul_one] using S⟩

private theorem coordinate_rates (t x : ℝ) :
    let y := d.Y (t,x)
    let M := d.m (t,x)
    let B := d.b (t,x)
    HasDerivAt (fun s => d.m (s,x)) (-(d.cc t y*(M*B)+d.sc t y)*M^2) t ∧
    HasDerivAt (fun s => d.m (t,s)) (-(d.cc t y*M)*M^2) x ∧
    HasDerivAt (fun s => d.b (s,x)) (-(d.sc t y*(M*B)+d.cc t y)) t ∧
    HasDerivAt (fun s => d.b (t,s)) (-(d.sc t y*M)) x := by
  intro y M B
  have h := (contDiff_infty_iff_deriv.mp d.L_smooth).2.differentiable (by simp)
  have T := wave_chain (deriv d.L) h (hasDerivAt_id' t) (d.Y_time t x)
  have S := wave_chain (deriv d.L) h (hasDerivAt_const x t) (d.Y_space t x)
  have R := antiwave_chain (deriv d.L) h (hasDerivAt_id' t) (d.Y_time t x)
  have K := antiwave_chain (deriv d.L) h (hasDerivAt_const x t) (d.Y_space t x)
  change HasDerivAt (fun r => d.cy r (d.Y (r,x))) (d.cc t y*(M*B)+d.sc t y*1) t at T
  change HasDerivAt (fun r => d.cy t (d.Y (t,r))) (d.cc t y*M+d.sc t y*0) x at S
  change HasDerivAt (fun r => d.ct r (d.Y (r,x))) (d.sc t y*(M*B)+d.cc t y*1) t at R
  change HasDerivAt (fun r => d.ct t (d.Y (t,r))) (d.sc t y*M+d.cc t y*0) x at K
  simp only [mul_one,mul_zero,add_zero] at T S R K
  have nz := (d.cy_pos t y).ne'
  refine ⟨?_,?_,R.neg,K.neg⟩
  · apply (T.inv nz).congr_deriv
    change -_ / (d.cy t y)^2 = -_ * ((d.cy t y)⁻¹)^2
    rw [inv_pow,div_eq_mul_inv]
  · apply (S.inv nz).congr_deriv
    change -_ / (d.cy t y)^2 = -_ * ((d.cy t y)⁻¹)^2
    rw [inv_pow,div_eq_mul_inv]

theorem metric_evolution (t x : ℝ) :
    deriv (fun s => d.m (s,x)) t =
      d.b (t,x)*deriv (fun s => d.m (t,s)) x + d.m (t,x)*deriv (fun s => d.b (t,s)) x := by
  obtain ⟨T,S,_,K⟩ := d.coordinate_rates t x
  rw [T.deriv,S.deriv,K.deriv]; ring

theorem shift_evolution (t x : ℝ) :
    deriv (fun s => d.b (s,x)) t =
      d.b (t,x)*deriv (fun s => d.b (t,s)) x + deriv (fun s => d.m (t,s)) x/(d.m (t,x))^3 := by
  obtain ⟨_,S,R,K⟩ := d.coordinate_rates t x
  rw [R.deriv,S.deriv,K.deriv]
  field_simp [(d.m_pos t x).ne']
  ring

/-- The ADM timelike margin for the coordinate time vector for the pulled-back metric. -/
theorem timelike (t x : ℝ) : (d.m (t,x))^2*(d.b (t,x))^2 < 1 := by
  let y := d.Y (t,x)
  have p := (inv_pos.mpr d.hi_pos).trans_le (d.L_slope (y+t))
  have n := (inv_pos.mpr d.hi_pos).trans_le (d.L_slope (y-t))
  change (((deriv d.L (y+t)+deriv d.L (y-t))/2)⁻¹)^2 *
    (-((deriv d.L (y+t)-deriv d.L (y-t))/2))^2 < 1
  field_simp [show 0 < (deriv d.L (y+t)+deriv d.L (y-t)) from add_pos p n]
  nlinarith only [mul_pos p n]

theorem initial_acceleration (x : ℝ) : HasDerivAt (fun s => d.b (s,x))
    (deriv (deriv d.F) x / (deriv d.F x)^3) 0 := by
  have hm : (fun s => d.m (0,s)) = deriv d.F := funext d.m_zero
  have E := d.shift_evolution 0 x
  rw [d.b_zero,zero_mul,zero_add,hm,d.m_zero] at E
  exact ((d.b_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0).hasDerivAt.congr_deriv E

#print axioms shift_evolution
#print axioms initial_acceleration
end EMKG.Full.Geometry.Longitudinal.Seed
