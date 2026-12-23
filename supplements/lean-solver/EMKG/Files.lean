import EMKG.Newton
import Lean.Data.Json
namespace EMKG
open Lean

def requireNat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError ("expected a natural number, got " ++ s))
  return n

/-- Decimal/exponential or fraction input, never routed through binary64 first. -/
def rational (s : String) : IO (Nat × Nat) := do
  if s.length > 2000 then throw (IO.userError "time string too long")
  let (n,d) ← match s.splitOn "/" with
    | [a,b] => do pure (← requireNat a,← requireNat b)
    | [a] => do
      let (t,e) ← match a.toLower.splitOn "e" with
        | [t] => pure (t,(0 : Int))
        | [t,r] => do
          let r := if r.startsWith "+" then (r.drop 1).toString else r
          let some e := r.toInt? | throw (IO.userError "invalid exponent")
          if e.natAbs > 1000 then throw (IO.userError "exponent out of range")
          pure (t,e)
        | _ => throw (IO.userError "invalid time")
      let (n,m) ← match t.splitOn "." with
        | [a] => do pure (← requireNat a,0)
        | [a,b] => do pure (← requireNat (a++b),b.length)
        | _ => throw (IO.userError "invalid decimal")
      pure (n * 10^e.toNat, 10^(m+(-e).toNat))
    | _ => throw (IO.userError "invalid fraction")
  if n == 0 || d == 0 then throw (IO.userError "time must be positive and finite")
  let g := Nat.gcd n d
  return (n/g,d/g)

def encode (x : State) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (8*x.size)
  for i in [:x.size] do
    let mut bits := x[i]!.toBits
    for _ in [:8] do
      b := b.push bits.toUInt8
      bits := bits >>> 8
  return b

def magic : ByteArray := ⟨#[147,78,85,77,80,89,1,0]⟩
def header (shape : String) : String :=
  "{'descr': '<f8', 'fortran_order': False, 'shape': (" ++ shape ++ "), }"

def readState (file : String) (L : Nat) : IO State := do
  let b ← IO.FS.readBinFile file
  let mut offset := 0
  if file.endsWith ".npy" then
    if b.size < 10 || (b.extract 0 8).data != magic.data then
      throw (IO.userError "expected NumPy v1.0 header")
    offset := 10 + b[8]!.toNat + 256*b[9]!.toNat
    let some text := String.fromUTF8? (b.extract 10 offset) | throw (IO.userError "invalid header")
    if text.trimAscii.toString != header (toString L ++ ", 22") then
      throw (IO.userError "expected canonical little-endian C-order NumPy (L,22) float64")
  if b.size != offset+L*22*8 then throw (IO.userError "input size mismatch")
  let mut a := FloatArray.emptyWithCapacity (L*22)
  for i in [:L*22] do
    let mut word : UInt64 := 0
    for j in [:8] do word := (word <<< 8) ||| b[offset+i*8+(7-j)]!.toUInt64
    a := a.push (Float.ofBits word)
  return a

def writeStates (file : String) (xs : Array State) (L : Nat) (path : Bool) : IO Unit := do
  if !path && xs.size != 1 then throw (IO.userError "expected one state")
  let out ← IO.FS.Handle.mk file .writeNew
  if file.endsWith ".npy" then
    let shape := (if path then toString xs.size ++ ", " else "") ++ toString L ++ ", 22"
    let text := header shape
    let size := 118
    if text.length ≥ size then throw (IO.userError "invalid shape")
    let pad := String.ofList (List.replicate (size-text.length-1) ' ')
    out.write ((magic.push size.toUInt8).push 0 ++ (text++pad++"\n").toUTF8)
  for x in xs do out.write (encode x)
  out.flush

/-- Serialize the exact finite binary64 value as JSON decimal, avoiding
the six-place rounding of Float.toString on the pinned version of Lean. -/
def number (v : Float) : Json := Id.run do
  if !v.isFinite then return .null
  if v == 0 then return .num ⟨0,0⟩
  let raw := v.toBits.toNat
  let e := (raw >>> 52) % 2048
  let m := raw % 2^52 + (if e == 0 then 0 else 2^52)
  let a := (max 1 e : Nat)
  let n : Nat := m * 5^(1075-a) * 2^(a-1075)
  let z : Int := if v < 0 then -(n : Int) else n
  return .num ⟨z,1075-a⟩

end EMKG
