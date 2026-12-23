import N18.Radial.ChartTinyDeltaShore

namespace N18.Radial.TinyNative.Delta

namespace Fjord
open Directed Quick N18.Radial.Fast

def stretch (g : Base) := max 1 (rat g.c.b / basic g)

def anchor (g : Base) := Word.pack g.c.a (g.c.a+1)

def ridge (g : Base) (b : BandData) (x : Word) (P : Position) : Beam :=
  let J := (g.c.prod g.t.normal).prod g.ik
  let e := P.e.flip b.dir
  let a := Word.one.add (((e.prod g.c).prod g.t).flip b.pos)
  let v := (g.t.prod (x.prod (J.prod J))).add (g.w.prod P.side)
  let k := (e.prod (anchor g)).prod v
  ⟨rat a.a,rat k.a⟩

def cash (q v : Rat) := min v (q*v)

def north (l u z₀ z₁ q c a b D : Rat) : Beam :=
  let h := min a b
  let x := Beam.boundary a (cash q (a*c-D)) z₀ z₁
  let y := Beam.boundary (a-h) (cash q ((a+h)*c-D)) z₀ z₁
  let t := Beam.best x y l u
  if 0 < c ∧ a*c ≤ D ∧ D ≤ (a+h)*c then Beam.best t ⟨2*a-D/c,0⟩ l u else t

def tile (q : Rat) (g : Base) (y : Parcel) : Sky.Tile :=
  let b := y.b
  if b.north then Sky.tile g y else
    let x := b.shift y.l (q*y.u)
    let P := project g b.a.lon x
    let L := ridge g b x P
    ⟨y,x,P,L,L.breakpoint y.l y.u⟩

@[noinline] def board (g : Base) (ts : List Parcel) := ts.map (tile (stretch g) g)

def loss (q : Rat) (F : Outline.Family) (g : Base) (t : Sky.Tile) :=
  if t.y.l < t.f then
    let P := if t.f = t.y.u then t.P else sweepAt g t.y.b t.y.l (q*t.f)
    [Sky.sheet F g t.y.b t.y.l t.f P]
  else []

@[noinline] def front (x : Wind) (ts : List Sky.Tile) :=
  let g := x.desk.frame
  let F := Outline.family x.desk.nodes
  Port.prepare x.raw (ts.flatMap (loss (stretch g) F g))

def retain (q : Rat) (D : Key → Node) (r : Rates) (g : Base) (p : Directed.Pair) (R : Inlet.Ledger)
    (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (t : Sky.Tile) : List Block :=
  let b := t.y.b
  let l := t.y.l
  let u := t.y.u
  let x := t.x
  let P := t.P
  if b.north then
    let z := rat P.z.a
    let e := Outline.mask F g b l u P
    let v := Pier.debit D e p R (Vane.longitude P) z
    let L := north l u z (rat P.z.b) q (basic g)
      (Quotes.toll r g pair b x P b.flag) (Quotes.toll r g pair b x P (!b.flag)) v
    [Sky.slim g b P l u (L.block e l u)]
  else
    let f := t.f
    if f < u then
      let R := if f = l then P else sweepAt g b f (q*u)
      let w := q*(u-f)
      let e := Outline.mask F g b 0 w R
      [Sky.slim g b R 0 w ((t.L.times (Quotes.toll r g pair b x P b.flag)).block e f u)]
    else []


open Cloud

@[noinline] def rows (s : Rat) (d : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := stretch d.frame
  ts.map fun t => Cache.mk (Cloud.fixed s t) (retain q d.nodes d.rates d.frame p R b F t)

def check (s : Rat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let bs := board d.frame ts
  let U := (Shore.board s d.nodes x.raw d.kernel).read
  let p := (front x bs).funded (contract U a)
  let rs := rows s d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Bounds.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  decide (0 < basic d.frame) && Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Fjord

end N18.Radial.TinyNative.Delta
