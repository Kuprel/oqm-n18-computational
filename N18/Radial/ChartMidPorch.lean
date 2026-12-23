import N18.Radial.ChartMidTerrace

namespace N18.Radial.Fast.Refine.Latitude.Porch

/-- Midpoints store the six entries directly. -/
structure Lane where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def avg (x y : Int) := (x+y+1)/2

@[noinline] def blend (u v : Slot → Int) : Lane :=
  let a := fun i => avg (u i) (v i)
  ⟨a (true,0),a (true,1),a (true,2),a (false,0),a (false,1),a (false,2)⟩

def Lane.read (v : @& Lane) (i : Slot) :=
  if i.1 then
    if i.2.val = 0 then v.a else if i.2.val = 1 then v.b else v.c
  else if i.2.val = 0 then v.d else if i.2.val = 1 then v.e else v.f

def midpoint (a b : Spot) : Spot :=
  let l := blend a.data.low b.data.low
  let h := blend a.data.high b.data.high
  let w := { a.data with low := l.read, high := h.read }
  ⟨w,save2 (fun s => (a.signed.get s + b.signed.get s)/2),Spot.mean a.fee b.fee⟩

/-- Cache both packed rows at each corner, independently of its cell weight. -/
structure Saved where
  point : Spot
  a : PriceRows.Block
  b : PriceRows.Block
  ha : a = PriceRows.row point.data.low
  hb : b = PriceRows.row point.data.high

def save (p : Spot) : Saved :=
  ⟨p,PriceRows.row p.data.low,PriceRows.row p.data.high,rfl,rfl⟩

abbrev Panel := Four Saved

def line (q : Panel) (a : Bool) : Two Saved :=
  save2 fun b =>
    if a then save (midpoint (at4 q (false,b)).point (at4 q (true,b)).point)
    else save (midpoint (at4 q (b,false)).point (at4 q (b,true)).point)

def branch (q : Panel) (M : Two Saved) (along s : Bool) : Panel :=
  save4 fun a => if along then
    if a.1 = s then at4 q a else M.get a.2
  else if a.2 = s then at4 q a else M.get a.1

def view (q : Panel) : Quad :=
  save4 fun i => (at4 q i).point

def push (s : List Express.Asset) (p : Saved) (w m : Int) :=
  Express.Asset.mk (p.point.weight w) m p.a p.b p.ha p.hb :: s

def pick (w : Two Int) (d : Floor) (q : Panel) (B : List Express.Asset) :=
  let raw := view q
  let f := save2 raw.keep
  let a := if d.f = 0 ∧ d.t = 0 then false else Posting.floorWins d raw f
  let send (s : List Express.Asset) (u v : Bool) :=
    let p := at4 q (u,v)
    push s p (w.get u) (if a then d.get u - p.point.fee else p.point.charge f.get)
  send (send (send (send B false false) false true) true false) true true

open Terrace (baseLine)

def cover : Nat → Terrace.Tree → Bool → Panel → List Express.Asset → List Express.Asset
  | _,.leaf w d,use,q,B => pick w (baseLine use d) q B
  | 0,.fork w d _ _ _,use,q,B => pick w (baseLine use d) q B
  | n+1,.fork w d s t u,use,q,B =>
    match (view q).cut false with
    | none => pick w (baseLine use d) q B
    | some a =>
      let m := line q a
      let sub := fun b =>
        let node := if a then (if b then t.get else s.get) else u.get
        cover n node use (branch q m a b)
      sub true (sub false B)

end N18.Radial.Fast.Refine.Latitude.Porch
