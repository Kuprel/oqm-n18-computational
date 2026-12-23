import N18.Radial.ChartMidMeridianJourney

namespace N18.Radial.TinyNative.Delta.Meridian.Sail
open Shifted Quick Fast

def project (g : Base) (f t a b : Word) (A : Arc) : Position :=
  let v := t.prod A.lon
  let z := a.add (g.w.prod v)
  let y := b.sub (g.h.prod v)
  let e := fold z
  ⟨f,(e.prod z).clamp,e,y,v,z⟩

@[noinline] def panels (F : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (s : Fence) :=
  let x := ((encode Kind.axis.root).add ((Cap.envelope s.l s.u).flip true)).clamp
  let f := (x.prod g.ik).clamp
  let t := f.normal
  let a := g.h.prod f
  let b := g.w.prod f
  let l := rat g.c.a
  let u := rat g.c.b
  (Surf.ring s.n).map fun A =>
    let B := BandData.mk .axis true true A
    let P := project g f t a b A
    let S := Vane.Pane.mk (Outline.mask F g B s.l s.u P) (Vane.longitude P)
    let w := Forge.toll r g pair B x P
    Sector.mk ⟨S,s.l,s.u,w B.flag,w (!B.flag),l,u⟩ P A g.ik

@[noinline] def build (D : Key → Node) (g : Base) (r : Rates)
    (ss : List Fence) (ts : List Track) : Journal.Book :=
  let main := ss.flatMap (panels (Outline.family D) g r (Forge.sheets r g))
  ⟨main,Travel.book D g r ts⟩

def deduction (q m : Rat) := q.num*m.num*Meter.unit/((q.den*m.den:Nat):Int)

def charge (D : Key → Node) (r : Meter.Rate) (q : Rat) :=
  r.caps.map fun k => Balance.Item.mk k.1 k.2 (deduction q (D k.1).m)

def ticket (D : Key → Node) (r : Meter.Rate) (B : Band) (h : Rat) : Balance.Ticket :=
  ⟨charge D r ((B.a+h)*B.l),charge D r ((B.a+h)*B.r),B.a-h⟩

def pack (D : Key → Node) (z : Sector) : Balance.Cell :=
  let B := z.band
  let r := Table.rate B.P
  ⟨z,r,ticket D r B 0,ticket D r B (max 0 (min B.b (slope B)))⟩

@[noinline] def cache (D : Key → Node) (g : Base) (b : Journal.Book) : Balance.ListBook :=
  ⟨b.main.map (pack D),b.aside,rat g.c.a,rat g.c.b⟩

end N18.Radial.TinyNative.Delta.Meridian.Sail
