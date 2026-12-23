import N18.Radial.ChartFirstInlandPunt

namespace N18.Radial.TinyNative.Delta.Quick.Yard
open N18.Radial.Fast N18.Radial.Fast.ShortProduct

def north (l u z₀ z₁ q c a b D : Rat) : Beam :=
  let h := min a b
  let g := a*c
  let f := (a+h)*c
  let x := Beam.boundary a (Fjord.cash q (g-D)) z₀ z₁
  let y := Beam.boundary (a-h) (Fjord.cash q (f-D)) z₀ z₁
  let t := Punt.best x y l u
  if 0 < c ∧ g ≤ D ∧ D ≤ f then Punt.best t ⟨2*a-D/c,0⟩ l u else t

def mask (F : Punt.Family) (g : Base) (b : BandData) (l u : Rat) (P : Position) : Envelope :=
  let hs := Punt.line F b.k.straight b.b
  let caps := Punt.sample hs P.z.a P.z.b
  let d := Word.one.subB (Bolt.mul P.z P.z)
  let v := Punt.angle P d
  let w : Weights := ⟨Punt.value v.a,Punt.value v.b⟩
  let h := Bolt.mul (Word.one.subB (Bolt.mul P.f P.f)) d.positive
  let r : Factor := ⟨decide (0 < d.a),max 0 h.a,max 0 h.b⟩
  ⟨caps,w,Mast.mass r b.a g.ik (encode (u-l)) (Glint.tune w)⟩

def retain (q : Rat) (D : Key → Node) (r : @& PairedRates.Bundle) (g : Base) (p : Directed.Pair) (R : Inlet.Ledger)
    (pair : Forge.Settings × Forge.Settings) (F : Punt.Family)
    (t : Sky.Tile) : List Block :=
  let b := t.y.b
  let l := t.y.l
  let u := t.y.u
  let x := t.x
  let P := t.P
  if b.north then
    let z := Punt.value P.z.a
    let e := mask F g b l u P
    let v := Pier.debit D e p R (Vane.longitude P) z
    let L := north l u z (Punt.value P.z.b) q (basic g)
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
  let F := Punt.family (Outline.family d.nodes)
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  (ts.flatMap (retain q d.nodes r d.frame p R b F)).map Outline.pack

@[noinline] def rows (s : Rat) (r : @& PairedRates.Bundle) (d : Desk) (p : Directed.Pair)
    (ts : List Sky.Tile) :=
  let F := Punt.family (Outline.family d.nodes)
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  ts.map fun t => Cloud.Cache.mk (Cloud.fixed s t) (retain q d.nodes r d.frame p R b F t)

def direct (D : Key → Node) (r : @& PairedRates.Bundle) (g : Base) (p : Directed.Pair) (R : Inlet.Ledger)
    (pair : Forge.Settings × Forge.Settings) (F : Punt.Family)
    (t : Sky.Tile) : List Block :=
  let b := t.y.b
  let l := t.y.l
  let u := t.y.u
  let x := t.x
  let P := t.P
  if b.north then
    let z := Punt.value P.z.a
    let e := mask F g b l u P
    let v := Pier.debit D e p R (Vane.longitude P) z
    let L := Punt.north l u z (Punt.value P.z.b) (basic g)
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
  let F := Punt.family (Outline.family d.nodes)
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  (ts.flatMap (direct d.nodes r d.frame p R b F)).map Outline.pack

end N18.Radial.TinyNative.Delta.Quick.Yard
