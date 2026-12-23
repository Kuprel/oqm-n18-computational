import N18.Radial.ChartMidShortcut

namespace N18.Radial.Fast.ShortProduct.Shortcuts

open DirectPath (Signs Leaf Leaves Junction leafAt)

/-- The fallback forces the full path only when a direct evaluation cannot be used. -/
def atom (p : @& Leaves) (t : @& Tree) (r : @& Thunk Route) (k : @& Option Leaf) :=
  match k with
  | none => Borrow.run t r.get
  | some e =>
    match leafAt p e with
    | none => Borrow.run t r.get
    | some a =>
      if Fused.fixed e.point then
        match Compact.loop e.point.lo e.point.hi (0:UInt64).toInt64 (0:UInt64).toInt64 a with
        | none => Borrow.run t r.get
        | some w => w
      else Borrow.run t r.get

def query (t : @& Table) (s : @& Signs Leaves) (neg : Bool) (r : @& Thunk Route)
    (k : @& Option Leaf) :=
  if neg then
    let v := atom s.neg t.neg r k
    if t.odd then v.oppB else v
  else atom s.pos t.pos r k

def pair (v : @& Duo) (a : @& Horner.Map) (l : @& Lookup) (neg : Bool)
    (r : @& Thunk Route) (k : @& Option Leaf) :=
  let x := query v.base a.first neg r k
  let y := query v.dest a.next neg r k
  Blend.blend l x y

def value (l : @& Lookup) (neg : Bool) (r : @& Thunk Route) (k : @& Option Leaf)
    (z u : @& Word) (a : @& Horner.Atlas) :=
  let b := pair a.source.base.val a.book.base l neg r k
  let p := pair a.source.lat.val a.book.lat l neg r k
  let w := pair a.source.axis.val a.book.axis l neg r k
  Fused.acc (Fused.acc b z p) u w

def direct (l : Lookup) (neg : Bool) (x z u : Word) :=
  let r := Thunk.mk fun _ => Fused.path 11 x
  let k := point 11 x 0 1
  value l neg r k z u

def first (l : Lookup) (x z u : Word) :=
  if 0 ≤ x.a then direct l false x z u
  else if x.b ≤ 0 then direct l true x.oppB z u
  else
    let v := { l with route := Fused.scan x }
    fun a => Compact.value a v (DirectPath.index v.route) z u

def signed (neg : Bool) (r : Route) := if neg then Scan.left r else Scan.right r

def fallback (l : Lookup) (neg : Bool) (r : Thunk Route) (x : Banks.Source) :=
  let v := { l with route := signed neg r.get }
  Ramp.sample x.t x.s v (Edges.request v.route)

def adjacent (l : Lookup) (neg : Bool) (r : Thunk Route) (e : Option Junction)
    (x : Banks.Source) :=
  match e with
  | none => fallback l neg r x
  | some i =>
    if hk : i.key < 2048 then
      let u := (if neg then x.neg else x.pos).get ⟨i.key,hk⟩
      if hw : i.l < u.n ∧ i.r < u.n then
        Banks.collect neg l x.t (u.l.get ⟨i.l,hw.1⟩) (u.r.get ⟨i.r,hw.2⟩)
      else fallback l neg r x
    else fallback l neg r x

def interval (l : Lookup) (neg : Bool) (x : Word) :=
  let r := Thunk.mk fun _ => Fused.path 11 x
  let e := edge 11 x 0 1
  adjacent l neg r e

def second (l : Lookup) (x : Word) :=
  if 0 ≤ x.a then interval l false x
  else if x.b ≤ 0 then interval l true x.oppB
  else
    let v := { l with route := Fused.scan x }
    let q := Edges.request v.route
    let e := DirectPath.hint q
    fun a => Banks.sample a v q e

end N18.Radial.Fast.ShortProduct.Shortcuts
