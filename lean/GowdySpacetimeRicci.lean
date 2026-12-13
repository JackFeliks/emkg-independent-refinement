import GowdySpacetimeConnection

/-! All Ricci components of the harmonic areal metric, prior to imposing the
Einstein equations. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Spacetime
open Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 4500000
local notation "D[" a "]" => Subsidiary.coordD a

private theorem table_map {α β : Type*} (F : α → β) (o a b c e f g h s : α) (m i j : Ix) :
    F (connTable o a b c e f g h s m i j) =
    connTable (F o) (F a) (F b) (F c) (F e) (F f) (F g) (F h) (F s) m i j := by
  unfold connTable
  repeat' split <;> try rfl

theorem gamma_partial (d : Frame) (k i a j : Ix) (p : SpaceTime) :
    md k (connection d i) p a j =
      let r := d.r p
      let m := d.m p
      let v := d.v p
      let w := d.w p
      let dr := if k=tI then r else 0
      let du := if k=tI then v else if k=xI then w else 0
      let dv := D[k] d.v p
      let dw := D[k] d.w p
      connTable 0 dv dw (dv/r^2 - 2*v*dr/r^3) (-(dr/r+2*du)/(2*r*m^2))
        (2*r*dr*w+r^2*dw) dv dw 0 a i j := by
  dsimp only
  let R := d.dr k p
  let M := d.dm k p
  let V := partial_of (i:=k) (z:=p) d.sv
  let W := partial_of (i:=k) (z:=p) d.sw
  have B := (partial_const k p 1).add V
  have C := V.mul ((R.mul R).inv (fun x => mul_ne_zero (d.rp x).ne' (d.rp x).ne'))
  have E := (((partial_const k p 2).mul R).mul (M.mul M)).inv
    (fun x => by dsimp; positivity [d.rp x,d.mp x])
  have F := (R.mul R).mul W
  have B' : D[k] (fun y => 1+d.v y) p = D[k] d.v p := by simpa using B.value
  have C' : D[k] (fun y => d.v y/d.r y^2) p =
      D[k] d.v p/d.r p^2 - 2*d.v p*(if k=tI then d.r p else 0)/d.r p^3 := by
    simp only [div_eq_mul_inv,pow_two]
    rw [C.value]
    field_simp [(d.rp p).ne']
    ring
  have E' : D[k] (fun y => 1/(2*d.r y*d.m y^2)) p =
      -((if k=tI then d.r p else 0)/d.r p + 2*(if k=tI then d.v p else if k=xI then d.w p else 0)) /
        (2*d.r p*d.m p^2) := by
    simp only [one_div,pow_two]
    rw [E.value]
    field_simp [(d.rp p).ne',(d.mp p).ne']
    ring
  have F' : D[k] (fun y => d.r y^2*d.w y) p = 2*d.r p*(if k=tI then d.r p else 0)*d.w p+
      d.r p^2*D[k] d.w p := by
    simp only [pow_two]
    rw [F.value]
    ring
  let A (a i j : Ix) : SF := connTable (fun _=>0) (fun y=>1+d.v y) d.w
    (fun y=>d.v y/d.r y^2) (fun y=>1/(2*d.r y*d.m y^2)) (fun y=>d.r y^2*d.w y)
    d.v d.w (fun _=>1/2) a i j
  have rep : (fun y => connection d i y a j) = A a i j := by
    funext y
    unfold A connection
    rw [table_map (fun f : SF => f y) (fun _=>0) (fun y=>1+d.v y) d.w (fun y=>d.v y/d.r y^2)
      (fun y=>1/(2*d.r y*d.m y^2)) (fun y=>d.r y^2*d.w y) d.v d.w (fun _=>1/2) a i j]
  unfold md
  rw [rep]
  unfold A
  rw [table_map (fun f : SF => D[k] f p),B',C',E',F',(partial_const k p 0).value,
    (partial_const k p (1/2)).value]

def ricciTable (r v w vt wx : ℝ) (i j : Ix) : ℝ :=
  if i=tI ∧ j=tI then -vt+r^2*wx+2*v+1/2
  else if (i=tI ∧ j=xI) ∨ (i=xI ∧ j=tI) then w
  else if i=xI ∧ j=xI then vt/r^2-wx else 0

/-- All components follow by differentiating the actual Christoffel symbols.
The commutation and orbit independence here concern the first derivatives
of the logarithmic length, and follow from the spacetime profile. -/
theorem ricci_formula (d : Frame) (cross : D[tI] d.w = D[xI] d.v)
    (inactive : ∀ i, i≠tI → i≠xI → D[i] d.v = 0 ∧ D[i] d.w = 0)
    (p : SpaceTime) (i j : Ix) :
    covariantRicci (leviCivita (metric4 d.r d.m) (inverse4 d.r d.m)) p i j =
      ricciTable (d.r p) (d.v p) (d.w p) (D[tI] d.v p) (D[xI] d.w p) i j := by
  have y := inactive yI (by decide) (by decide)
  have z := inactive zI (by decide) (by decide)
  rw [connection_exact]
  revert i j
  apply index_four <;> apply index_four <;>
    simp (config := {decide := true}) [covariantRicci,curvatureForm,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
      Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Fintype.sum_option,Fin.sum_univ_three,
      gamma_partial,connection,connTable,ricciTable,cross,y.1,y.2,z.1,z.2]
  all_goals field_simp [(d.rp p).ne',(d.mp p).ne']
  all_goals ring

theorem harmonic (d : Frame) (a : Ix) (p : SpaceTime) :
    (∑ i, ∑ j, inverse4 d.r d.m p i j * leviCivita (metric4 d.r d.m) (inverse4 d.r d.m) i p a j)=0 := by
  rw [connection_exact]
  revert a
  apply index_four <;> simp (config := {decide := true}) [connection,connTable,inverse4,diagTable,
    Fintype.sum_option,Fin.sum_univ_three]
  all_goals field_simp [(d.rp p).ne',(d.mp p).ne']
  all_goals ring

/-- Curvature of the two transverse coordinate directions supplies a
pointwise Riemann witness even where the scalar gradient vanishes. -/
theorem orbit_curvature (d : Frame) (p : SpaceTime) :
    curvatureForm (leviCivita (metric4 d.r d.m) (inverse4 d.r d.m)) yI zI p yI zI =
      1/(4*d.r p*(d.m p)^2) := by
  rw [connection_exact]
  simp (config := {decide := true}) [curvatureForm,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
    Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,gamma_partial,connection,connTable]
  ring

#print axioms ricci_formula
#print axioms orbit_curvature
end EMKG.Full.Geometry.Gowdy.Spacetime
