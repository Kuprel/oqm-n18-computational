import N18.Radial.ChartMidMeridianSail

namespace N18.Radial.TinyNative.Delta.Meridian.Sounder
open Shifted Quick Fast

structure Strip where
  lo : Int
  hi : Int

def extend (l : Rat) (z : Balance.Cell) (v : Strip) :=
  if z.info.band.low = l then
    ⟨min v.lo z.info.source.z.a,max v.hi z.info.source.z.b⟩
  else v

@[noinline] def bounds (cs : List Balance.Cell) (l : Rat) :=
  cs.foldr (extend l) (Strip.mk radix (-radix))

def hits (b : Strip) (z : Word) :=
  decide (b.lo ≤ b.hi ∧ b.lo ≤ z.b ∧ z.a ≤ b.hi)

def check (cs : List Balance.Cell) (v : Sector) :=
  hits (bounds cs v.band.low) v.source.z

@[noinline] def row (F : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (cs : List Balance.Cell) (s : Fence) :=
  let range := bounds cs s.l
  if range.hi < range.lo then [] else
  let x := ((encode Kind.axis.root).add ((Cap.envelope s.l s.u).flip true)).clamp
  let f := (x.prod g.ik).clamp
  let t := f.normal
  let a := g.h.prod f
  let b := g.w.prod f
  let l := rat g.c.a
  let u := rat g.c.b
  (Surf.ring s.n).filterMap fun A =>
    let B := BandData.mk .axis true true A
    let P := Sail.project g f t a b A
    if !(hits range P.z) then none else
    let S := Vane.Pane.mk (Outline.mask F g B s.l s.u P) (Vane.longitude P)
    let w := Forge.toll r g pair B x P
    some <| Sector.mk ⟨S,s.l,s.u,w B.flag,w (!B.flag),l,u⟩ P A g.ik

@[noinline] def make (D : Key → Node) (g : Base) (r : Rates)
    (cs : List Balance.Cell) (ss : List Fence) :=
  let zs := ss.flatMap (row (Outline.family D) g r (Forge.sheets r g) cs)
  zs.map (Sail.pack D)

end N18.Radial.TinyNative.Delta.Meridian.Sounder
