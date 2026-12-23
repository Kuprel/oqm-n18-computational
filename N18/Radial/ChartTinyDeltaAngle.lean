import N18.Radial.ChartTinyDeltaEnvelope

namespace N18.Radial.TinyNative.Delta
open N18.Radial.Fast


def halve (x : Word) := (Word.one.add x).half.sqrt0.clamp

def cosine : Nat → Nat → Word
  | 0,i => if i = 0 then Word.one else Word.one.opp
  | n+1,i =>
    if i ≤ 2^n then halve (cosine n i)
    else (halve (cosine n (2^(n+1)-i))).opp

def sineTwice (x : Word) := (x.normal.prod x).two

def sineFour (x : Word) := ((sineTwice x).prod ((x.prod x).two.sub Word.one)).two

def piInv := Cap.envelope (318309886183/1000000000000) (318309886184/1000000000000)

structure Arc where
  span : Word
  first : Word
  second : Word
  lon : Word

def arc (n i : Nat) : Arc :=
  let a := cosine n i
  let b := cosine n (i+1)
  let x := (((sineTwice b).sub (sineTwice a)).prod piInv).half
  let y := (((sineFour b).sub (sineFour a)).prod piInv).half.half
  let d := encode (1/2^n)
  ⟨d,(d.sub x).half,((((d.two.add d).sub x.two.two).add y).half.half.half),Word.pack b.a a.b⟩

def rat (x : Int) : Rat := (x:Rat)/Word.unit

structure Factor where
  use : Bool
  lo : Int
  hi : Int

def ratios (f z : Word) : Factor :=
  let a := Word.one.sub (f.prod f)
  let b := Word.one.sub (z.prod z)
  let h := a.prod b.positive
  ⟨decide (0 < b.a),min Word.unit (max 0 h.a),max 0 h.b⟩

def factorCost (r : Factor) (A : Arc) (j : Fin 3) : Word :=
  if r.use then
    let l := Word.point r.lo
    let u := Word.point r.hi
    match j with
    | 0 => ((u.prod u).prod A.second).half
    | 1 => u.prod (A.first.sub (l.prod A.second))
    | _ => ((A.span.sub (l.two.prod A.first)).add ((l.prod l).prod A.second)).half
  else A.span.half

def amounts (r : Factor) (A : Arc) (k : Word) (L : Rat) : Row Rat :=
  Vector.ofFn fun j => max 0 (rat (((factorCost r A j).prod k).prod (encode L)).b)

end N18.Radial.TinyNative.Delta
