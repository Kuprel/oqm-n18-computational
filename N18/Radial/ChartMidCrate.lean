import N18.Radial.ChartMidRay

namespace N18.Radial.MidCalc
open N18.Radial.Fast


/- Two lossless transports for proposals. Soundness uses the check of the
decoded hints, with exactly the same inequalities as ordinary packets. -/
namespace Crate

@[inline] def code (b : ByteArray) (j : Nat) :=
  if h : j < b.size then b[j].toNat - 35 else 0

@[inline] def zeros (v : ByteArray) (n : Nat) :=
  Fin.foldl n (fun a _ => a.push 48) v

@[inline] def copy (v s : ByteArray) (j n : Nat) :=
  Fin.foldl n (fun a k => a.push ((Deltas.digit s (j+k.val)+48).toUInt8)) v

/-- Expand eight-digit matrix words, eliding leading zeros. -/
def wordsLoop (b : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0,_,out => out
  | fuel+1,j,out =>
    if j < b.size then
      let p := code b j
      if p = 91 then
        let n := 2 + Deltas.digit b (j+1)
        wordsLoop b fuel (j+2) (zeros out (n*8))
      else
        let w := if p < 9 then p else if p < 12 then 4 else if p < 21 then 5
          else if p < 61 then 6 else if p < 84 then 7 else 8
        let d := if p < 9 then 0 else if p < 12 then p-8 else if p < 21 then p-11
          else if p < 61 then p-20 else if p < 84 then p-60 else p-83
        let a := zeros out (8-w)
        let z := if d = 0 then a else a.push (48+d).toUInt8
        let n := if d = 0 then w else w-1
        wordsLoop b fuel (j+1+n) (copy z b (j+1) n)
    else out

def words (s : String) :=
  let b := s.toUTF8
  let v := wordsLoop b b.size 0 (ByteArray.emptyWithCapacity (b.size*2))
  (String.fromUTF8? v).getD ""

/-- Four independent second differences, resetting with an absolute
three-digit cap whenever a difference is too large. -/
def capsLoop (s : ByteArray) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → ByteArray → ByteArray
  | 0,_,_,_,_,_,_,_,_,_,out => out
  | fuel+1,j,a,b,c,d,e,f,g,h,out =>
    if j < s.size then
      let p := code s j
      let v := if p < 56 then 2*a+p-e-28
        else if p < 84 then 2*a+(p-56)*64+Deltas.digit s (j+1)-e-896
        else if p < 91 then 2*a+(p-84)*4096+Hints.digits s (j+1) 2-e-14336
        else Deltas.index (Hints.digits s (j+1) 3)
      let n := if p < 56 then 1 else if p < 84 then 2 else if p < 91 then 3 else 4
      capsLoop s fuel (j+n) b c d v f g h a (Deltas.put out v)
    else out

def caps (s : String) :=
  let b := s.toUTF8
  let v := capsLoop b b.size 0 131072 131072 131072 131072 131072 131072 131072 131072
    (ByteArray.emptyWithCapacity (3*b.size))
  (String.fromUTF8? v).getD ""

end Crate

end N18.Radial.MidCalc
