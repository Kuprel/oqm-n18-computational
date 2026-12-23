import N18.Radial.ChartMidTickPrice

namespace N18.Radial.TinyNative.Delta.Quick.Forge
open N18.Radial.Fast

def chargesAt (t : Ticks.Table) (w : Values) (q : Weights) : Key → Rat :=
  let x := Ticks.scaled q.low
  let y := Ticks.scaled q.high
  if Ticks.exactAt q.low x && Ticks.exactAt q.high y then
    fun i => (t.get i).top x y
  else fun i => q.price (w.get i)

def debit (t : Ticks.Table) (D : Key → Node) (e : Envelope) (w : Values) (l : Rat) :=
  let h := chargesAt t w e.weights
  let ys := e.caps.map fun u => (u.1,u.2,h u.1)
  let r := (ys.map fun u =>
    let k := (D u.1).m
    if 0 < k then u.2.2 / k else 0).foldr max 0
  if 0 < l then min r (max 0 (Envelope.bound (ys.map fun u => u.2) / l)) else r

structure Blend where
  a : Word
  b : Word

def blend (m : Int) : Blend :=
  let c := Word.pack m m
  let a := c.prod Word.one
  ⟨Word.one.sub a,a.add (c.prod Word.zero)⟩

def Blend.use (g : Blend) (p q : Word) :=
  (g.a.prod p).add (g.b.prod q)

structure Settings where
  i : Word
  u : Word
  low : Blend
  high : Blend

def settings (r : Rates) (g : Base) (a : Bool) : Settings :=
  let i := (Word.one.add ((g.c.flip a).prod g.t)).positive
  let m := (Word.one.sub (g.c.prod r.d)).prod i
  ⟨i,(g.c.add (g.t.flip a)).prod i,blend m.a,blend m.b⟩

def scanAt (k : Kind) (x e : Word) :=
  scan (if k.straight then (e.prod x).intersect Word.one.sym else x)

def read (p : TinyNative.Slopes) (k : Kind) (s : Scan) (z u e : Word) :=
  if k.straight then
    ((p.base.query true s).sub (z.prod (p.lat.query true s))).add (u.prod (p.axis.query true s))
  else
    let v := (p.base.query true s).add ((e.prod z).prod (p.lat.query true s))
    if k = .half then v.opp else v

def mix (r : Rates) (d : Settings) (k : Kind) (x z e : Word) :=
  let s := scanAt k x e
  let p := read (r.p.pick k) k s z d.u e
  let q := read (r.q.pick k) k s z d.u e
  (d.low.use q p).hull (d.high.use q p)

def sheets (r : Rates) (g : Base) := (settings r g true,settings r g false)

def quote (r : Rates) (g : Base) (pair : Settings × Settings) (b : BandData) (x z : Word)
    (e a : Bool) : Rat :=
  let d := if a then pair.1 else pair.2
  let v := Word.one.flip e
  let X := ((x.add ((v.prod g.c).prod z)).prod d.i).intersect Word.one.sym
  rat (mix r d b.k X z v).a

def toll (r : Rates) (g : Base) (pair : Settings × Settings) (b : BandData)
    (x : Word) (P : Position) (e : Bool) :=
  let ask := quote r g pair b x P.z e
  max 0 (if 0 < P.e.a then ask e else if P.e.b < 0 then ask (!e)
    else min (ask e) (ask (!e)))

def ridge (g : Base) (b : BandData) (x : Word) (P : Position) : Beam :=
  let J := (g.c.prod g.t.normal).prod g.ik
  let e := (P.e.flip b.dir).prod g.c
  let a := Word.one.add ((e.prod g.t).flip b.pos)
  let v := (g.t.prod (x.prod (J.prod J))).add (g.w.prod P.side)
  let k := e.prod v
  ⟨rat a.a,rat k.a⟩

def retain (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Settings × Settings) (b : BandData) (l u : Rat) : List Block :=
  let x := b.shift l u
  let P := project g b.a.lon x
  let a := toll r g pair b x P b.flag
  if b.north then
    let z := rat P.z.a
    let e := P.mask D g b l u
    let v := debit t D e p z
    let L := Beam.north l u z (rat P.z.b) (basic g) a (toll r g pair b x P (!b.flag)) v
    [L.block e l u]
  else
    let L := ridge g b x P
    let f := L.breakpoint l u
    if f < u then
      let e := if f = l then P.mask D g b l u else exposure D g b f u
      [(L.times a).block e f u]
    else []

@[noinline] def stockFor (x : Desk) (p : Values) (ts : List Parcel) :=
  let t := Ticks.table p
  let s := sheets x.rates x.frame
  let bs := ts.flatMap fun y => retain x.nodes x.rates x.frame p t s y.b y.l y.u
  bs.map pack

end N18.Radial.TinyNative.Delta.Quick.Forge
