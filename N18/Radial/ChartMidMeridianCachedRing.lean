import N18.Radial.ChartMidMeridianBrisk
import N18.Radial.ChartMidMeridianSounder

namespace N18.Radial.TinyNative.Delta.Meridian.CachedRing
open Shifted Quick Fast
open Sounder (bounds hits)

/-- These arc lists are independent of both the frame and the fence. -/
@[noinline] def twelve := Surf.ring 12
@[noinline] def thirteen := Surf.ring 13
@[noinline] def fourteen := Surf.ring 14
@[noinline] def fifteen := Surf.ring 15

def choose (f : Nat → List Arc) (a b c d : List Arc) (n : Nat) :=
  if n = 12 then a else if n = 13 then b else
  if n = 14 then c else if n = 15 then d else f n

theorem choose_eq (f : Nat → List Arc) (n : Nat) :
    choose f (f 12) (f 13) (f 14) (f 15) n = f n := by
  unfold choose
  by_cases a : n = 12
  · subst n
    rfl
  rw [if_neg a]
  by_cases b : n = 13
  · subst n
    rfl
  rw [if_neg b]
  by_cases c : n = 14
  · subst n
    rfl
  rw [if_neg c]
  by_cases d : n = 15
  · subst n
    rfl
  rw [if_neg d]

def ring := choose Surf.ring twelve thirteen fourteen fifteen

theorem ring_eq (n : Nat) : ring n = Surf.ring n := choose_eq Surf.ring n

@[noinline] def panels (F : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (s : Fence) :=
  let x := ((encode Kind.axis.root).add ((Cap.envelope s.l s.u).flip true)).clamp
  let f := (x.prod g.ik).clamp
  let t := f.normal
  let a := g.h.prod f
  let b := g.w.prod f
  let l := rat g.c.a
  let u := rat g.c.b
  (ring s.n).map fun A =>
    let B := BandData.mk .axis true true A
    let P := Sail.project g f t a b A
    let S := Vane.Pane.mk (Outline.mask F g B s.l s.u P) (Vane.longitude P)
    let w := Quotes.toll r g pair B x P
    Sector.mk ⟨S,s.l,s.u,w B.flag,w (!B.flag),l,u⟩ P A g.ik


@[noinline] def main (D : Key → Node) (g : Base) (r : Rates) (ss : List Fence) :=
  let z := ss.flatMap (panels (Outline.family D) g r (Forge.sheets r g))
  z.map (Sail.pack D)

theorem panels_eq : panels = Brisk.panels := by
  funext F g r p s
  simp only [panels, Brisk.panels, ring_eq]

theorem main_eq (D : Key → Node) (g : Base) (r : Rates) (ss : List Fence) :
    main D g r ss = (Sail.cache D g (Brisk.build D g r ss [])).main := by
  rw [main,panels_eq]
  rfl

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
  (ring s.n).filterMap fun A =>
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


theorem row_eq : row = Sounder.row := by
  funext F g r p cs s
  simp only [row, Sounder.row, ring_eq]

theorem make_eq : make = Sounder.make := by
  funext D g r cs ss
  rw [make,row_eq]
  rfl

end N18.Radial.TinyNative.Delta.Meridian.CachedRing
