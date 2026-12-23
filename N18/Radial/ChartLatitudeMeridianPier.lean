import N18.Radial.ChartMidMeridianBrisk

namespace N18.Radial.TinyNative.Delta.Meridian.Berth
open Shifted Quick Fast
open Travel (quote fee full)
set_option maxHeartbeats 620000
set_option maxRecDepth 8192

/-- The initial pass can share all arcs that occur at a given level. -/
@[noinline] def level4 := Surf.ring 4
@[noinline] def level5 := Surf.ring 5
@[noinline] def level6 := Surf.ring 6
@[noinline] def level7 := Surf.ring 7
@[noinline] def level8 := Surf.ring 8
@[noinline] def level9 := Surf.ring 9
@[noinline] def level10 := Surf.ring 10
@[noinline] def level11 := Surf.ring 11
@[noinline] def level12 := Surf.ring 12

def select (f : Nat → List Arc) (a4 a5 a6 a7 a8 a9 a10 a11 a12 : List Arc) (n : Nat) :=
  if n = 4 then a4 else
  if n = 5 then a5 else
  if n = 6 then a6 else
  if n = 7 then a7 else
  if n = 8 then a8 else
  if n = 9 then a9 else
  if n = 10 then a10 else
  if n = 11 then a11 else
  if n = 12 then a12 else
  f n

theorem select_eq (f : Nat → List Arc) (n : Nat) :
    select f (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) n = f n := by
  unfold select
  by_cases h4 : n = 4
  · subst n
    rfl
  rw [if_neg h4]
  by_cases h5 : n = 5
  · subst n
    rfl
  rw [if_neg h5]
  by_cases h6 : n = 6
  · subst n
    rfl
  rw [if_neg h6]
  by_cases h7 : n = 7
  · subst n
    rfl
  rw [if_neg h7]
  by_cases h8 : n = 8
  · subst n
    rfl
  rw [if_neg h8]
  by_cases h9 : n = 9
  · subst n
    rfl
  rw [if_neg h9]
  by_cases h10 : n = 10
  · subst n
    rfl
  rw [if_neg h10]
  by_cases h11 : n = 11
  · subst n
    rfl
  rw [if_neg h11]
  by_cases h12 : n = 12
  · subst n
    rfl
  rw [if_neg h12]

def ring := select Surf.ring level4 level5 level6 level7 level8 level9 level10 level11 level12

theorem ring_eq (n : Nat) : ring n = Surf.ring n := select_eq Surf.ring n

@[noinline] def lay (H : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (T : Track) (F : Fence) :=
  let root := encode T.k.root
  let L := Cap.envelope F.l F.u
  let X := (root.add (L.flip T.pos)).clamp
  let S := X.normal
  let R := Shifted.turn g T.a
  let d := if T.a then pair.1 else pair.2
  let E := Word.one.flip T.e
  let w := Span.cue r d T.k X (E.flip T.a)
  let l := Ticks.scaled F.l
  let u := -Ticks.scaled (-F.u)
  let k := encode (F.u-F.l)
  let n := (2:Int)^F.n
  let x := R.h.prod X
  let y := R.w.prod X
  let h := (encode T.width).b
  let dir := if T.k = .half then !T.b else T.b
  let flag := if T.pos then dir else !dir
  let m := g.c.flip dir
  let j := (g.t.flip T.e).prod root
  let q := Shifted.den g T.a
  let bounds := q.prod L
  let hs := Outline.line H T.k.straight T.b
  (ring F.n).filterMap fun a =>
    let v := S.prod a.lon
    let z := x.add (R.w.prod v)
    let z' := z.flip T.e
    let Z := z'.clamp
    let D := m.prod (Z.sub j)
    let Y := bounds.sub D
    if 0 ≤ z'.b ∧ 0 ≤ Y.b ∧ Y.a ≤ h then
      let P : Position := ⟨X,Z,E,y.sub (R.h.prod v),v,z⟩
      let t := fun _ : Unit =>
        quote r g pair T.k ((root.add (Y.flip T.pos)).clamp) Z (!flag) (!T.a)
      let c := fee q (w Z) l u D.a t
      let cs := Outline.sample hs (rat Z.a) (rat Z.b)
      some (Meridian.Basis.fill cs P.angle (Vane.longitude P) c n (full X P a k))
    else none

@[noinline] def book (D : Key → Node) (g : Base) (r : Rates) (ts : List Track) :=
  let H := Outline.family D
  let pair := Forge.sheets r g
  ts.flatMap fun T => T.spans.flatMap (lay H g r pair T)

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

@[noinline] def build (D : Key → Node) (g : Base) (r : Rates)
    (ss : List Fence) (ts : List Track) : Journal.Book :=
  let main := ss.flatMap (panels (Outline.family D) g r (Forge.sheets r g))
  ⟨main,book D g r ts⟩


theorem lay_eq : lay = Travel.draw := by
  funext H g r pair T F
  simp only [lay, Travel.draw, ring_eq]

theorem book_eq : book = Travel.book := by
  funext D g r ts
  simp only [book, Travel.book, lay_eq]

theorem panels_eq : panels = Brisk.panels := by
  funext F g r p s
  simp only [panels, Brisk.panels, ring_eq]

theorem build_eq : build = Brisk.build := by
  funext D g r ss ts
  simp only [build, Brisk.build, panels_eq, book_eq]

end N18.Radial.TinyNative.Delta.Meridian.Berth
