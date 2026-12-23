import N18.Radial.ChartMidJetTail
import N18.Radial.ChartMidJetBlendField

namespace N18.Radial.Fast.ShortProduct.Compact

open DirectPath

@[inline] def acceptable (lo hi : Int64) :=
  decide ((18446462598732840960:UInt64).toInt64 ≤ lo) && decide (lo ≤ hi) &&
    decide (hi ≤ (281474976710656:UInt64).toInt64)

/-- Keep all four endpoints unboxed in the main loop. Exceptional
    coefficients use the original tree evaluation at the call site. -/
def loop (u v lo hi : Int64) (p : @& List Word) : Option Word :=
  match p with
  | [] => some (Word.mk lo hi none)
  | a::as =>
    if acceptable lo hi then
      let z := (0:UInt64).toInt64
      let l := Lanes.floor (if z ≤ lo then u else v) lo
      let h := -Lanes.floor (if hi ≤ z then -u else -v) hi
      if Bolt.usable a && (Bolt.light l && Bolt.light h) then
        loop u v (a.lo+l) (a.hi+h) as
      else none
    else none

def atom (p : @& Leaves) (t : @& Tree) (r : @& Route) (k : @& Option Leaf) :=
  match k with
  | none => Borrow.run t r
  | some e =>
    match leafAt p e with
    | none => Borrow.run t r
    | some a =>
      if Fused.fixed e.point then
        match loop e.point.lo e.point.hi (0:UInt64).toInt64 (0:UInt64).toInt64 a with
        | none => Borrow.run t r
        | some w => w
      else Borrow.run t r

def query (t : @& Table) (s : @& Signs Leaves) (r : @& Scan) (k : @& Option Leaf) :=
  match r with
  | .right p => atom s.pos t.pos p k
  | .left p =>
    let v := atom s.neg t.neg p k
    if t.odd then v.oppB else v
  | .both .. => Borrow.query t r

def pair (v : @& Duo) (a : @& Horner.Map) (l : @& Lookup) (k : @& Option Leaf) :=
  let x := query v.base a.first l.route k
  let y := query v.dest a.next l.route k
  Blend.blend l x y

def value (a : @& Horner.Atlas) (l : @& Lookup) (k : @& Option Leaf) (z u : @& Word) :=
  let b := pair a.source.base.val a.book.base l k
  let p := pair a.source.lat.val a.book.lat l k
  let w := pair a.source.axis.val a.book.axis l k
  Fused.acc (Fused.acc b z p) u w

end N18.Radial.Fast.ShortProduct.Compact
