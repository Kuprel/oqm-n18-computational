import N18.Radial.ChartMidTwin

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Deltas

/-- Convert a compact cap hint to an index in sign and magnitude order. -/
@[inline] def index (n : Nat) : Nat :=
  let m := n / 64
  let a := m / 2 + 1024 * (n % 64)
  if m % 2 = 0 then 131072 + a else 131072 - a

@[inline] def raw (i : Nat) : Nat :=
  let a := if i < 131072 then 131072 - i else i - 131072
  let e := a / 1024 - 1
  ((a - e * 1024) * 2 + (if i < 131072 then 1 else 0)) * 64 + e

@[inline] def put (out : ByteArray) (i : Nat) : ByteArray :=
  let n := raw i
  ((out.push (48+n/4096%64).toUInt8).push (48+n/64%64).toUInt8).push (48+n%64).toUInt8

@[inline] def digit (input : ByteArray) (j : Nat) :=
  if h : j < input.size then input[j].toNat - 48 else 0

/-- Maintain one preceding value for each of the four role indices.
The values are untrusted proposals and undergo the original cap checks. -/
def loop (input : ByteArray) : Nat → Nat → Nat → Nat → Nat → Nat → ByteArray → ByteArray
  | 0,_,_,_,_,_,out => out
  | n+1,j,a,b,c,d,out =>
    if j < input.size then
      let p := digit input j
      let val := if p < 32 then a + p - 16
        else if p < 63 then a + (p-32)*64 + digit input (j+1) - 992
        else index (Hints.digits input (j+1) 3)
      let inc := if p < 32 then 1 else if p < 63 then 2 else 4
      loop input n (j+inc) b c d val (put out val)
    else out

def inflate (s : String) : String :=
  let m := s.toUTF8
  let bytes := loop m m.size 0 131072 131072 131072 131072
    (ByteArray.emptyWithCapacity (3*m.size))
  (String.fromUTF8? bytes).getD ""

end Deltas

end N18.Radial.MidCalc
