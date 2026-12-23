import N18.Radial.ChartTinyDeltaRoute

namespace N18.Radial.TinyNative.Delta.Shifted
open N18.Radial.Fast

structure Cell where
  p : Parcel
  e : Bool
  a : Bool

def den (g : Base) (a : Bool) := Word.one.add ((g.c.flip a).prod g.t)

def turn (g : Base) (a : Bool) : Base :=
  let i := (den g a).positive
  let h := (g.t.add (g.c.flip a)).prod i
  let w := (g.c.normal.prod g.t.normal).prod i
  ⟨g.c,g.t,Word.one,h,w⟩

namespace Cell

def point (B : Cell) (g : Base) : Position :=
  let R := turn g B.a
  let r := B.p.b.shift B.p.l B.p.u
  let v := r.normal.prod B.p.b.a.lon
  let z := (R.h.prod r).add (R.w.prod v)
  let y := (R.w.prod r).sub (R.h.prod v)
  ⟨r,(z.flip B.e).clamp,Word.one.flip B.e,y,v,z⟩

def shift (B : Cell) (g : Base) (P : Position) :=
  (g.c.flip B.p.b.dir).prod (P.z.sub ((g.t.flip B.e).prod (encode B.p.b.k.root)))

def available (B : Cell) (g : Base) (P : Position) :=
  ((den g B.a).prod (Cap.envelope B.p.l B.p.u)).sub (B.shift g P)

def original (B : Cell) (g : Base) (P : Position) :=
  ((encode B.p.b.k.root).add ((B.available g P).flip B.p.b.pos)).clamp

def possible (B : Cell) (g : Base) (P : Position) (width : Rat) :=
  let Y := B.available g P
  decide (0 ≤ (P.raw.flip B.e).b ∧ 0 ≤ Y.b ∧ Y.a ≤ (encode width).b)

def rate (B : Cell) (g : Base) (r : Rates) (P : Position) :=
  let i := (den g B.a).positive
  let u := (g.c.add (g.t.flip B.a)).prod i
  let e := P.e.flip B.a
  let m := (Word.one.sub (g.c.prod r.d)).prod i
  Cap.mix (r.p.pick B.p.b.k) (r.q.pick B.p.b.k) B.p.b.k P.f P.z u e m

def opposite (B : Cell) (g : Base) (r : Rates) (P : Position) :=
  quoteAt r g B.p.b (B.original g P) P.z (!B.p.b.flag) (!B.a)

end Cell

end N18.Radial.TinyNative.Delta.Shifted
