import N18.Radial.ChartFirstInlandKetch

namespace N18.Radial.TinyNative.Delta.Quick.Mast
open N18.Radial.Fast N18.Radial.Fast.ShortProduct

def squeeze (r : Factor) : Factor :=
  ⟨r.use,min Word.unit r.lo,r.hi⟩

def cost (r : Factor) (A : Arc) (j : Fin 3) : Word :=
  if r.use then
    let l := Word.point r.lo
    let u := Word.point r.hi
    match j with
    | 0 => (Bolt.mul (Bolt.mul u u) A.second).half
    | 1 => Bolt.mul u (A.first.subB (Bolt.mul l A.second))
    | _ => ((A.span.subB (Bolt.mul l.two A.first)).sumB (Bolt.mul (Bolt.mul l l) A.second)).half
  else A.span.half

def top (r : Factor) (A : Arc) (k e : Word) (j : Fin 3) :=
  max 0 (Bolt.mul (Bolt.mul (cost r A j) k) e).b

def cap (q : Rat) (v : Int) := -((-q.num*v)/(2*(q.den:Int)))

def second (r : Factor) (A : Arc) (k e : Word) (q : Rat) :=
  if r.use then cap q (top (Glint.shift r q) A k e 2)
  else top r A k e 1

def mass (r : Factor) (A : Arc) (k e : Word) (q : Rat) : Row Rat :=
  let s := squeeze r
  let x := top s A k e 0
  let y := top s A k e 1
  let z := top s A k e 2
  let m := second r A k e q
  let n := if Word.unit < r.lo then min z (top r A k e 2) else z
  ⟨#[rat x,rat (min y m),rat n],rfl⟩

def mask (F : Outline.Family) (g : Base) (b : BandData) (l u : Rat) (P : Position) : Envelope :=
  let hs := Outline.line F b.k.straight b.b
  let caps := Outline.sample hs (rat P.z.a) (rat P.z.b)
  let w := P.weights
  let r := Glint.ratios P.f P.z
  ⟨caps,w,mass r b.a g.ik (encode (u-l)) (Glint.tune w)⟩

def retain (q : Rat) (D : Key → Node) (r : @& PairedRates.Bundle) (g : Base) (p : Directed.Pair) (R : Inlet.Ledger)
    (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (t : Sky.Tile) : List Block :=
  let b := t.y.b
  let l := t.y.l
  let u := t.y.u
  let x := t.x
  let P := t.P
  if b.north then
    let z := rat P.z.a
    let e := mask F g b l u P
    let v := Pier.debit D e p R (Vane.longitude P) z
    let L := Fjord.north l u z (rat P.z.b) q (basic g)
      (PairedRates.toll r g pair b x P b.flag) (PairedRates.toll r g pair b x P (!b.flag)) v
    [L.block e l u]
  else
    let f := t.f
    if f < u then
      let R := if f = l then P else sweepAt g b f (q*u)
      let w := q*(u-f)
      let e := mask F g b 0 w R
      [(t.L.times (PairedRates.toll r g pair b x P b.flag)).block e f u]
    else []


@[noinline] def stock (r : @& PairedRates.Bundle) (d : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  (ts.flatMap (retain q d.nodes r d.frame p R b F)).map Outline.pack

@[noinline] def rows (s : Rat) (r : @& PairedRates.Bundle) (d : Desk) (p : Directed.Pair)
    (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  ts.map fun t => Cloud.Cache.mk (Cloud.fixed s t) (retain q d.nodes r d.frame p R b F t)

def direct (D : Key → Node) (r : @& PairedRates.Bundle) (g : Base) (p : Directed.Pair) (R : Inlet.Ledger)
    (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (t : Sky.Tile) : List Block :=
  let b := t.y.b
  let l := t.y.l
  let u := t.y.u
  let x := t.x
  let P := t.P
  if b.north then
    let z := rat P.z.a
    let e := mask F g b l u P
    let v := Pier.debit D e p R (Vane.longitude P) z
    let L := Beam.north l u z (rat P.z.b) (basic g)
      (PairedRates.toll r g pair b x P b.flag) (PairedRates.toll r g pair b x P (!b.flag)) v
    [L.block e l u]
  else
    let f := t.f
    if f < u then
      let R := if f = l then P else sweepAt g b f u
      let e := mask F g b f u R
      [(t.L.times (PairedRates.toll r g pair b x P b.flag)).block e f u]
    else []


@[noinline] def harbor (r : @& PairedRates.Bundle) (d : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  (ts.flatMap (direct d.nodes r d.frame p R b F)).map Outline.pack

end N18.Radial.TinyNative.Delta.Quick.Mast
