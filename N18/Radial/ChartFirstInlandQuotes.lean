import N18.Radial.ChartMidFees
import N18.Radial.ChartFirstFusedField

namespace N18.Radial.TinyNative.Delta.Quick.Quotes
open N18.Radial.Fast
open N18.Radial.Fast.ShortProduct

def read (p : TinyNative.Slopes) (k : Kind) (s : Scan) (z u e : Word) :=
  let a := Fused.query p.base s
  let b := Fused.query p.lat s
  if k.straight then
    Fused.acc (a.subB (Bolt.mul z b)) u (Fused.query p.axis s)
  else
    let v := Fused.acc a (Bolt.mul e z) b
    if k = .half then v.oppB else v

def blend (d : Forge.Blend) (p q : Word) :=
  Fused.acc (Bolt.mul d.a p) d.b q

def mix (r : Rates) (d : Forge.Settings) (k : Kind) (x z e : Word) :=
  let s := Fused.scan (if k.straight then (Bolt.mul e x).intersect Word.one.sym else x)
  let p := read (r.p.pick k) k s z d.u e
  let q := read (r.q.pick k) k s z d.u e
  (blend d.low q p).hull (blend d.high q p)

def quote (r : Rates) (g : Base) (pair : Forge.Settings × Forge.Settings) (b : BandData)
    (x z : Word) (e a : Bool) : Rat :=
  let d := if a then pair.1 else pair.2
  let v := Word.one.flip e
  let X := (Bolt.mul (Fused.acc x (Bolt.mul v g.c) z) d.i).intersect Word.one.sym
  rat (mix r d b.k X z v).a

def toll (r : Rates) (g : Base) (pair : Forge.Settings × Forge.Settings) (b : BandData)
    (x : Word) (P : Position) (e : Bool) : Rat :=
  let ask := quote r g pair b x P.z e
  max 0 (if 0 < P.e.a then ask e else if P.e.b < 0 then ask (!e)
    else min (ask e) (ask (!e)))

def retain (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (b : BandData) (l u : Rat) : List Block :=
  let x := b.shift l u
  let P := project g b.a.lon x
  if b.north then
    let z := rat P.z.a
    let e := Outline.mask F g b l u P
    let v := Forge.debit t D e p z
    let L := Beam.north l u z (rat P.z.b) (basic g)
      (toll r g pair b x P b.flag) (toll r g pair b x P (!b.flag)) v
    [L.block e l u]
  else
    let L := Forge.ridge g b x P
    let f := L.breakpoint l u
    if f < u then
      let e := if f = l then Outline.mask F g b l u P else Outline.mask F g b f u (sweepAt g b f u)
      [(L.times (toll r g pair b x P b.flag)).block e f u]
    else []

@[noinline] def stockFor (x : Desk) (p : Values) (ts : List Parcel) :=
  let t := Ticks.table p
  let s := Forge.sheets x.rates x.frame
  let F := Outline.family x.nodes
  let bs := ts.flatMap fun y => retain x.nodes x.rates x.frame p t s F y.b y.l y.u
  bs.map Outline.pack

end N18.Radial.TinyNative.Delta.Quick.Quotes

namespace N18.Radial.TinyNative.Delta.Quick.Strata
open N18.Radial.Fast
open N18.Radial.Fast.ShortProduct

structure View where
  x : Word
  f : Word
  normal : Word
  north : Word
  south : Word

def prepare (g : Base) (b : BandData) (l u : Rat) : View :=
  let x := b.shift l u
  let f := (Bolt.mul x g.ik).clamp
  ⟨x,f,f.normal,Bolt.mul g.h f,Bolt.mul g.w f⟩

def position (g : Base) (s : View) (w : Word) : Position :=
  let v := Bolt.mul s.normal w
  let Z := Fused.acc s.north g.w v
  let X := s.south.subB (Bolt.mul g.h v)
  let e := fold Z
  ⟨s.f,(Bolt.mul e Z).clamp,e,X,v,Z⟩

def retain (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (q : Word) (s : View) (b : BandData) (l u : Rat) : List Block :=
  let x := s.x
  let P := position g s b.a.lon
  if b.north then
    let z := rat P.z.a
    let e := Outline.mask F g b l u P
    let v := Forge.debit t D e p z
    let L := Beam.north l u z (rat P.z.b) (basic g)
      (Quotes.toll r g pair b x P b.flag) (Quotes.toll r g pair b x P (!b.flag)) v
    [L.block e l u]
  else
    let L := Fees.ridge g q b x P
    let f := L.breakpoint l u
    if f < u then
      let e := if f = l then Outline.mask F g b l u P else Outline.mask F g b f u (sweepAt g b f u)
      [(L.times (Quotes.toll r g pair b x P b.flag)).block e f u]
    else []

def partition (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (q : Word) (a : Corridor) :=
  a.spans.flatMap fun s =>
    let h := prepare g ⟨a.k,a.b,a.pos,arc 0 0⟩ s.l s.u
    (arcs s.n).flatMap fun w =>
      retain D r g p t pair F q h ⟨a.k,a.b,a.pos,w⟩ s.l s.u

@[noinline] def stockFor (x : Desk) (p : Values) :=
  let t := Ticks.table p
  let s := Forge.sheets x.rates x.frame
  let F := Outline.family x.nodes
  let q := Fees.fixed x.frame
  let bs := x.lanes.flatMap (partition x.nodes x.rates x.frame p t s F q)
  bs.map Outline.pack

end N18.Radial.TinyNative.Delta.Quick.Strata
