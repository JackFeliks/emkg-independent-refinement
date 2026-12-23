import Init

/- Arithmetic of one compressed row. Column 22 is the additive term. -/
namespace RowBridge

structure Row where
  a : List Nat
  d : Nat
  deriving BEq

def Row.words (r : Row) : List Nat := r.a ++ [r.d]

def checkRow (r : Row) : Bool :=
  decide (r.a.length = 22 ∧ r.a.sum + r.d < 65536)

private theorem wordCount (a : List Nat) (d : Nat) :
    (a ++ [d]).length = a.length + 1 := by
  induction a with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem sound (r : Row) (ok : checkRow r = true) :
    r.a.length = 22 ∧ r.words.length = 23 ∧
    r.a.sum < 65536 ∧ r.a.sum + r.d < 65536 := by
  have h : r.a.length = 22 ∧ r.a.sum + r.d < 65536 := of_decide_eq_true ok
  have hlen : r.words.length = 23 :=
    (wordCount r.a r.d).trans (congrArg Nat.succ h.1)
  exact ⟨h.1, hlen, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h.2, h.2⟩

-- Step 1, site 2589, field 6. The two lines follow the two blocks at a site.
def sample : Row :=
  ⟨[4588, 808, 685, 8019, 2458, 37, 4477, 1, 701, 3, 60,
    4, 1, 1, 1270, 1, 116, 4, 1, 1, 1, 1], 42286⟩

theorem specimen :
    checkRow sample = true ∧ sample.a.sum = 23238 ∧
    sample.a.sum + sample.d = 65524 ∧ 65536 - (sample.a.sum + sample.d) = 12 := by
  decide

theorem boundaries :
    checkRow { sample with d := 42297 } = true ∧
    checkRow { sample with d := 42298 } = false ∧
    checkRow { sample with d := 42299 } = false ∧
    checkRow ⟨sample.a.tail, 0⟩ = false ∧
    checkRow ⟨sample.a ++ [0], 0⟩ = false := by
  decide

#print axioms sound
#print axioms specimen
#print axioms boundaries

/- Executable scan. The reading of files and decoding of words are outside
   the proof. A row is 23 unsigned little-endian words, each two bytes. -/
def decode (b : ByteArray) (k : Nat) : Row :=
  let word := fun j => b[46*k + 2*j]!.toNat + 256 * b[46*k + 2*j + 1]!.toNat
  ⟨(List.range 22).map word, word 22⟩

def rowCount := 16384 * 22

def scan (n : Nat) (path : String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  unless b.size == rowCount * 46 do
    throw <| IO.userError s!"step {n} invalid byte count {b.size}"
  let mut visited := 0
  let mut q := 0
  let mut p := 0
  let mut ties := 0
  let mut first := 0
  for k in [0:rowCount] do
    let r := decode b k
    unless checkRow r do
      throw <| IO.userError s!"step {n} invalid row {k} total {r.a.sum + r.d}"
    visited := visited + 1
    let v := r.a.sum
    q := max q v
    let t := v + r.d
    if t > p then
      p := t
      ties := 0
      first := k
    if t == p then ties := ties + 1
  unless visited == rowCount do
    throw <| IO.userError s!"step {n} visited {visited} rows"
  if n == 1 then
    unless first == 2589*22 + 6 && ties == 1 && decode b first == sample do
      throw <| IO.userError "step 1 specimen mismatch"
  IO.println s!"step {n} rows {visited} q {q} p {p} ties {ties} first site {first/22} field {first%22}"

end RowBridge

def main (paths : List String) : IO Unit := do
  unless paths.length == 4 do
    throw <| IO.userError "expected four decoded tables in order"
  for (path, n) in paths.zipIdx 1 do
    RowBridge.scan n path
