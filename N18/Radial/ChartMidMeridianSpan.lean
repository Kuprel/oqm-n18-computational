import N18.Radial.ChartMidMeridianTable

namespace N18.Radial.TinyNative.Delta.Meridian.Span
open Shifted Quick N18.Radial.Fast

def pane (F : Outline.Family) (b : BandData) (P : Position) : Vane.Pane :=
  let hs := Outline.line F b.k.straight b.b
  let caps := Outline.sample hs (rat P.z.a) (rat P.z.b)
  ⟨⟨caps,P.weights,Vector.replicate 3 0⟩,Vane.longitude P⟩

@[noinline] def slope (p : TinyNative.Slopes) (k : Kind) (s : Scan) (u e : Word) : Word → Word :=
  let b := p.base.query true s
  let l := p.lat.query true s
  if k.straight then
    let v := u.prod (p.axis.query true s)
    fun z => (b.sub (z.prod l)).add v
  else fun z =>
    let v := b.add ((e.prod z).prod l)
    if k = .half then v.opp else v

@[noinline] def cue (r : Rates) (d : Forge.Settings) (k : Kind) (x e : Word) : Word → Word :=
  let s := Forge.scanAt k x e
  let p := slope (r.p.pick k) k s d.u e
  let q := slope (r.q.pick k) k s d.u e
  fun z =>
    let a := p z
    let b := q z
    (d.low.use b a).hull (d.high.use b a)

def charge (g : Base) (r : Rates) (pair : Forge.Settings × Forge.Settings)
    (quote : Word → Word) (B : Cell) (P : Position) : Shifted.Charge :=
  let q := den g B.a
  let a := quote P.z
  let d := rat (B.shift g P).a
  let t := if 0 < d then max 0 (min (rat a.a)
    (Forge.quote r g pair B.p.b (B.original g P) P.z (!B.p.b.flag) (!B.a))) else 0
  ⟨rat (q.prod a).a, 2*d*t, max B.p.l (d / rat q.b)⟩

def bend (R : Base) (e : Bool) (x t y : Word) : Position :=
  let v := t.prod y
  let z := (R.h.prod x).add (R.w.prod v)
  let w := (R.w.prod x).sub (R.h.prod v)
  ⟨x,(z.flip e).clamp,Word.one.flip e,w,v,z⟩

@[noinline] def draw (H : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (T : Track) (F : Fence) :=
  let X := ((encode T.k.root).add ((Cap.envelope F.l F.u).flip T.pos)).clamp
  let S := X.normal
  let R := turn g T.a
  let d := if T.a then pair.1 else pair.2
  let w := cue r d T.k X ((Word.one.flip T.e).flip T.a)
  let l := F.u-F.l
  let b := 1/(2:Rat)^F.n
  (Surf.ring F.n).filterMap fun a =>
    let B : Cell := ⟨⟨⟨T.k,T.b,T.pos,a⟩,F.l,F.u⟩,T.e,T.a⟩
    let P := bend R T.e X S a.lon
    if B.possible g P T.width then
      let A : Panel := ⟨pane H B.p.b P,B.p.u,b,charge g r pair w B P⟩
      some (Table.fill ⟨A,moments P a Word.one l⟩)
    else none

@[noinline] def book (D : Key → Node) (g : Base) (r : Rates) (ts : List Track) :=
  let H := Outline.family D
  let pair := Forge.sheets r g
  ts.flatMap fun T => T.spans.flatMap (draw H g r pair T)

end N18.Radial.TinyNative.Delta.Meridian.Span
