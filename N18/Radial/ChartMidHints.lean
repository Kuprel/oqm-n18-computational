import N18.Radial.ChartMidFactor

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Hints

/-- The packed values are only proposals. Every consumed value is
subject to the same integer inequalities as an unpacked proposal. -/
def digits (a : ByteArray) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let v := if h : p+n < a.size then a[p+n].toNat - 48 else 0
    digits a p n * 64 + v

def signed (x : Nat) : Int := if x%2 == 0 then x/2 else -Int.ofNat (x/2)

def word (a : ByteArray) (i : Nat) := signed (digits a (8*i) 8)

def compact (a : ByteArray) (i : Nat) :=
  let x := digits a (3*i) 3
  signed (x/64)*2^(x%64)

def matrix (a : ByteArray) (p n k : Nat) : Mat n k :=
  Mat.save fun i j => word a (p+i.val*k+j.val)

def factor (a : ByteArray) (k m : Nat) : Factor k m :=
  let b := 88*(k+m)
  ⟨matrix a 0 88 k,matrix a (88*k) 88 m,
   cache (fun i => word a (b+i.val)),cache (fun i => word a (b+88+i.val)),
   word a (b+176),word a (b+177)⟩

def prefixRows (r : Fin 13 → Nat) (n : Nat) : Nat :=
  Fin.foldl 13 (fun a i => if i.val < n then a+r i else a) 0

structure Source where
  main : ByteArray
  caps : ByteArray
  exact : Bool
  begin : Cache 13 Nat
  width : Nat

def unpack (x y : String) (exact : Bool) (r : Fin 13 → Nat) (c : Nat) : Source :=
  ⟨x.toUTF8,y.toUTF8,exact,cache (fun i => prefixRows r i.val),prefixRows r 13*c*4⟩

def tag (s : Pair) : Nat :=
  if s.1 then (if s.2 then 0 else 1) else (if s.2 then 2 else 3)

def bid (S : Source) (n c : Nat) (i : Fin 13) (j k : Nat) (s : Pair) :=
  let p := n*S.width + ((S.begin.get i+j)*c+k)*4 + tag s
  if S.exact then word S.caps p else compact S.caps p

end Hints

end N18.Radial.MidCalc
