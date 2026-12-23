import N18.Radial.ChartFirstInlandMast

namespace N18.Radial.TinyNative.Delta.Quick.Punt
open N18.Radial.Fast N18.Radial.Fast.ShortProduct

def value (v : Int) : Rat := Rat.divInt v Word.unit

def point (b : Beam) (l : Rat) :=
  b.slope.num*l.num*b.bias.den + b.bias.num*b.slope.den*l.den

def total (b : Beam) (x y : Int) :=
  b.slope.num*x*b.bias.den + b.bias.num*b.slope.den*y

def norm (b : Beam) : Int := b.slope.den*b.bias.den

def beats (a b : Beam) (l u : Rat) :=
  let x := l.num*u.den+u.num*l.den
  let y : Int := 2*(l.den:Int)*u.den
  decide (total a x y * norm b ≤ total b x y * norm a)

def best (a b : Beam) (l u : Rat) :=
  if 0 ≤ point b l ∧ (point a l < 0 ∨ beats a b l u) then b else a

def north (l u z₀ z₁ c a b D : Rat) : Beam :=
  let h := min a b
  let g := a*c
  let f := (a+h)*c
  let x := Beam.boundary a (g-D) z₀ z₁
  let y := Beam.boundary (a-h) (f-D) z₀ z₁
  let t := best x y l u
  if 0 < c ∧ g ≤ D ∧ D ≤ f then best t ⟨2*a-D/c,0⟩ l u else t

structure Ramp where
  data : Outline.Ramp
  good : Bool
  left : Int
  right : Int
  top : Int
  base : Int
  den : Int

def slope (a : Outline.Ramp) : Ramp :=
  ⟨a,decide (a.a < a.b),Ticks.scaled a.a,-Ticks.scaled (-a.b),
    (a.a.den:Int)*a.slope.num,a.a.num*radix*a.slope.num,
    radix*a.a.den*a.slope.den⟩

def height (r : @& Ramp) (z : Int) : Rat :=
  if r.good then
    if z ≤ r.left then 0 else if r.right ≤ z then 1 else Rat.divInt (z*r.top-r.base) r.den
  else r.data.height (value z)

structure Hat where
  id : Key
  l : Int
  u : Int
  up : Ramp
  down : Ramp

def hat (h : Outline.Hat) : Hat :=
  ⟨h.id,-Ticks.scaled (-h.up.a),Ticks.scaled h.down.b,slope h.up,slope h.down⟩

def cap (h : @& Hat) (l u : Int) :=
  if h.l ≤ u ∧ l ≤ h.u then max 0 (height h.up u - height h.down l) else 0

abbrev Family := (List Hat × List Hat) × (List Hat × List Hat)

def family (F : Outline.Family) : Family :=
  ((F.1.1.map hat,F.1.2.map hat),(F.2.1.map hat,F.2.2.map hat))

def line (F : @& Family) (s b : Bool) :=
  let row := if s then F.1 else F.2
  if b then row.1 else row.2

def sample (hs : List Hat) (l u : Int) :=
  hs.filterMap fun h =>
    let v := cap h l u
    if 0 < v then some (h.id,v) else none

def mass (r : Factor) (A : Arc) (k e : Word) : Row Rat :=
  ⟨#[value (Mast.top r A k e 0),value (Mast.top r A k e 1),value (Mast.top r A k e 2)],rfl⟩

def angle (P : Position) (d : Word) :=
  if 0 < d.a then (Bolt.mul (Bolt.mul P.num P.num) d.positive).clamp
  else Word.one.clamp.hull Word.zero

def mask (F : Family) (g : Base) (b : BandData) (l u : Rat) (P : Position) : Envelope :=
  let hs := line F b.k.straight b.b
  let caps := sample hs P.z.a P.z.b
  let d := Word.one.subB (Bolt.mul P.z P.z)
  let v := angle P d
  let h := Bolt.mul (Word.one.subB (Bolt.mul P.f P.f)) d.positive
  let r : Factor := ⟨decide (0 < d.a),min Word.unit (max 0 h.a),max 0 h.b⟩
  ⟨caps,⟨value v.a,value v.b⟩,mass r b.a g.ik (encode (u-l))⟩
  
open PairedRates

open Strata

def retain (D : Key → Node) (r : @& Bundle) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Family)
    (q : Word) (s : View) (b : BandData) (l u : Rat) : List Block :=
  let x := s.x
  let P := Strata.position g s b.a.lon
  if b.north then
    let z := value P.z.a
    let e := mask F g b l u P
    let v := Forge.debit t D e p z
    let L := north l u z (value P.z.b) (basic g)
      (PairedRates.toll r g pair b x P b.flag) (PairedRates.toll r g pair b x P (!b.flag)) v
    [L.block e l u]
  else
    let L := Fees.ridge g q b x P
    let f := L.breakpoint l u
    if f < u then
      let e := if f = l then mask F g b l u P else mask F g b f u (sweepAt g b f u)
      [(L.times (PairedRates.toll r g pair b x P b.flag)).block e f u]
    else []

def partition (D : Key → Node) (r : @& Bundle) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Family)
    (q : Word) (a : Corridor) :=
  a.spans.flatMap fun s =>
    let h := Strata.prepare g ⟨a.k,a.b,a.pos,arc 0 0⟩ s.l s.u
    (arcs s.n).flatMap fun w =>
      retain D r g p t pair F q h ⟨a.k,a.b,a.pos,w⟩ s.l s.u

@[noinline] def stock (r : @& Bundle) (x : Desk) (p : Values) :=
  let t := Ticks.table p
  let s := Forge.sheets x.rates x.frame
  let F := family (Outline.family x.nodes)
  let q := Fees.fixed x.frame
  let bs := x.lanes.flatMap (partition x.nodes r x.frame p t s F q)
  bs.map Outline.pack

end N18.Radial.TinyNative.Delta.Quick.Punt
