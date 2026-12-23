import N18.Radial.ChartMidMeridianBasis

namespace N18.Radial.TinyNative.Delta.Meridian.Travel
open Shifted Quick Fast

def quote (r : Rates) (g : Base) (pair : Forge.Settings × Forge.Settings)
    (k : Kind) (x z : Word) (e a : Bool) :=
  let d := if a then pair.1 else pair.2
  let v := Word.one.flip e
  let X := ((x.add ((v.prod g.c).prod z)).prod d.i).intersect Word.one.sym
  (Forge.mix r d k X z v).a

def floorPart (d a t : Int) := 2*d*max 0 (min a t)/radix

def loPart (l d u : Int) :=
  if 0 < u then max l (d*radix/u)
  else max l (Ticks.scaled (rat d / rat u))

def fee (q a : Word) (l h d : Int) (t : Unit → Int) : Meter.Fee :=
  let bill := if 0 < d then floorPart d a.a (t ()) else 0
  ⟨loPart l d q.b,h,bill,(q.prod a).a⟩

def full (X : Word) (P : Position) (A : Arc) (k : Word) : Row Int :=
  let r := ratios X P.z
  Vector.ofFn (Meridian.Basis.full r A k)

@[noinline] def draw (H : Outline.Family) (g : Base) (r : Rates)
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
  (Surf.ring F.n).filterMap fun a =>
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
  ts.flatMap fun T => T.spans.flatMap (draw H g r pair T)

end N18.Radial.TinyNative.Delta.Meridian.Travel
