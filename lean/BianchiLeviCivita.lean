import BianchiContracted

/-! The torsion-free metric connection, obtained from the coordinate metric
and its matrix inverse. The contracted Bianchi identity is a consequence of
this explicit construction. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1800000

def firstChristoffel (g : EndField) (i : Index) : EndField :=
  fun z a j => (md i g z a j + md j g z a i - md a g z i j) / 2

def leviCivita (g Q : EndField) (i : Index) : EndField := Q * firstChristoffel g i

theorem smooth_firstChristoffel {g : EndField} (hg : smoothEnd g) (i : Index) :
    smoothEnd (firstChristoffel g i) := fun a j =>
  ((((hg.md i a j).add (hg.md j a i)).sub (hg.md a i j)).div_const _)

theorem smooth_leviCivita {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q) (i : Index) :
    smoothEnd (leviCivita g Q i) := hQ.mul (smooth_firstChristoffel hg i)

theorem symmetric_md {g : EndField} (hs : trans g = g) (k : Index) :
    trans (md k g) = md k g := by rw [trans_md,hs]

theorem leviCivita_torsionFree {g : EndField} (hs : trans g = g) (Q : EndField) :
    TorsionFree (leviCivita g Q) := by
  intro i j z a
  change (∑ b, Q z a b * firstChristoffel g i z b j) =
    ∑ b, Q z a b * firstChristoffel g j z b i
  apply Finset.sum_congr rfl
  intro b _
  have h : md b g z j i = md b g z i j :=
    congrArg (fun F : EndField => F z i j) (symmetric_md hs b)
  simp only [firstChristoffel,h]
  ring

theorem invert_left {g Q : EndField} (h : g*Q = 1) : Q*g = 1 := by
  funext z
  exact mul_eq_one_comm.mp (congrFun h z)

theorem symmetric_inverse {g Q : EndField} (hs : trans g = g) (h : g*Q = 1) : trans Q = Q := by
  have e := congrArg trans h
  have h1 : trans (1 : EndField) = 1 := funext fun _ => Matrix.transpose_one
  rw [h1] at e
  rw [trans_mul,hs] at e
  calc trans Q = trans Q * (g*Q) := by rw [h,mul_one]
       _ = Q := by rw [← mul_assoc,e,one_mul]

theorem metric_parallel {g Q : EndField} (hs : trans g = g) (h : g*Q = 1) (i : Index) :
    md i g = trans (leviCivita g Q i) * g + g * leviCivita g Q i := by
  rw [leviCivita,trans_mul,symmetric_inverse hs h,mul_assoc,invert_left h,mul_one,
    ← mul_assoc,h,one_mul]
  funext z a j
  have sym (k a j : Index) : md k g z j a = md k g z a j :=
    congrArg (fun F : EndField => F z a j) (symmetric_md hs k)
  change md i g z a j =
    (md i g z j a + md a g z j i - md j g z i a) / 2 +
    (md i g z a j + md j g z a i - md a g z i j) / 2
  rw [sym i a j,sym a i j,sym j i a]
  ring

theorem md_one (i : Index) : md i (1 : EndField) = 0 := by
  funext z a b
  change coordD i (fun _ => (1 : Matrix Index Index ℝ) a b) z = 0
  cases i <;> simp [coordD]

theorem leviCivita_inverse_parallel {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q)
    (hs : trans g = g) (h : g*Q = 1) : ParallelInverse (leviCivita g Q) Q := by
  intro i
  have e := congrArg (md i) h
  rw [md_mul hg hQ,md_one,metric_parallel hs h i] at e
  have k := congrArg (fun F : EndField => Q*F) e
  change Q * ((trans (leviCivita g Q i)*g + g*leviCivita g Q i)*Q + g*md i Q) = Q * 0 at k
  rw [mul_zero,mul_add,add_mul,mul_add,← mul_assoc Q g,invert_left h,one_mul,
    mul_assoc (trans _) g,h,mul_one,← mul_assoc Q (g * _),← mul_assoc Q g,invert_left h,
    one_mul] at k
  apply eq_neg_of_add_eq_zero_left
  simpa only [add_comm,add_left_comm,add_assoc] using k

theorem leviCivita_firstKind {g Q : EndField} (hs : trans g = g) (h : g*Q = 1)
    (z : SpaceTime) :
    FirstKindAt (fun a b w => g w a b) (fun k a b w => leviCivita g Q a w k b) z := by
  intro c a b
  have e : g * leviCivita g Q a = firstChristoffel g a := by
    rw [leviCivita,← mul_assoc,h,one_mul]
  have entry := congrArg (fun F : EndField => F z c b) e
  change (∑ k, g z c k * leviCivita g Q a z k b) = _ at entry
  have sym (a b : Index) : g z a b = g z b a :=
    congrArg (fun F : EndField => F z b a) hs
  have ds (k a b : Index) : md k g z a b = md k g z b a :=
    congrArg (fun F : EndField => F z b a) (symmetric_md hs k)
  change 2 * (∑ k, g z k c * leviCivita g Q a z k b) =
    md a g z b c + md b g z a c - md c g z a b
  simp_rw [sym _ c]
  rw [entry]
  change 2 * ((md a g z c b + md b g z c a - md c g z a b) / 2) = _
  rw [ds a c b,ds b c a]
  ring

theorem leviCivita_contracted {g Q : EndField} (hg : smoothEnd g) (hQ : smoothEnd Q)
    (hs : trans g = g) (h : g*Q = 1) (j : Index) (z : SpaceTime) :
    2 * (∑ a, mixedD (leviCivita g Q) (mixedRicci (raisedCurvature (leviCivita g Q) Q)) a a j z) =
      coordD j (scalarRicci (raisedCurvature (leviCivita g Q) Q)) z :=
  twice_contracted (smooth_leviCivita hg hQ) hQ (leviCivita_inverse_parallel hg hQ hs h)
    (symmetric_inverse hs h) (leviCivita_torsionFree hs Q) _ _

#print axioms leviCivita_contracted
end EMKG.Full.Geometry.Subsidiary
