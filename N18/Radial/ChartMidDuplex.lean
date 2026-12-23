import N18.Radial.ChartMidCouplet

namespace N18.Radial.Fast.ShortProduct.Couplet

open DirectPath (Signs Leaf Leaves)

abbrev Book := Signs (Cache 2048 (Option Chain))

def component {α : Type} (s : Signs α) (b : Bool) := if b then s.neg else s.pos

def zip (p q : Leaves) := cache fun i =>
  match p.get i,q.get i with
  | some xs,some ys => pack xs ys
  | _,_ => none

def book (a : Horner.Map) : Book :=
  ⟨zip a.first.pos a.next.pos,zip a.first.neg a.next.neg⟩

structure Catalog where
  material : Joint.Material
  blocks : Triple Book

def openBook (a : Joint.Material) :=
  let m := a.origin.book
  Catalog.mk a ⟨book m.base,book m.lat,book m.axis⟩

def prepare (s : Two Joint.Material) := save2 fun b => openBook (s.get b)

def attempt (z : @& Book) (neg : Bool) (k : @& Option Leaf) : Option (Word × Word) :=
  match k with
  | none => none
  | some e =>
    if h : e.key < 2048 then
      if Fused.fixed e.point then
        match (component z neg).get ⟨e.key,h⟩ with
        | some p => run p e.point
        | none => none
      else none
    else none

def orient (neg : Bool) (t : Table) (x : Word) := if neg && t.odd then x.oppB else x

def pair (v : @& Duo) (a : @& Horner.Map) (l : @& Lookup) (neg : Bool)
    (r : @& Thunk Route) (k : @& Option Leaf) (z : @& Book) :=
  match attempt z neg k with
  | none => Shortcuts.pair v a l neg r k
  | some (x,y) => Blend.blend l (orient neg v.base x) (orient neg v.dest y)

def value (l : @& Lookup) (neg : Bool) (r : @& Thunk Route) (k : @& Option Leaf)
    (z u : @& Word) (s : @& Catalog) :=
  let a := s.material.origin
  let b := pair a.source.base.val a.book.base l neg r k s.blocks.base
  let p := pair a.source.lat.val a.book.lat l neg r k s.blocks.lat
  let w := pair a.source.axis.val a.book.axis l neg r k s.blocks.axis
  Fused.acc (Fused.acc b z p) u w

def direct (l : Lookup) (neg : Bool) (x z u : Word) :=
  let r := Thunk.mk fun _ => Fused.path 11 x
  let k := Shortcuts.point 11 x 0 1
  value l neg r k z u

def first (l : Lookup) (x z u : Word) :=
  if 0 ≤ x.a then direct l false x z u
  else if x.b ≤ 0 then direct l true x.oppB z u
  else
    let v := { l with route := Fused.scan x }
    fun a => Compact.value a.material.origin v (DirectPath.index v.route) z u

end N18.Radial.Fast.ShortProduct.Couplet
