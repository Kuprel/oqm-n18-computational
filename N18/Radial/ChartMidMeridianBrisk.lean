import N18.Radial.ChartMidMeridianPact
import N18.Radial.ChartFirstInlandQuotes

namespace N18.Radial.TinyNative.Delta.Meridian.Brisk
open Shifted Quick Fast

@[noinline] def panels (F : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (s : Fence) :=
  let x := ((encode Kind.axis.root).add ((Cap.envelope s.l s.u).flip true)).clamp
  let f := (x.prod g.ik).clamp
  let t := f.normal
  let a := g.h.prod f
  let b := g.w.prod f
  let l := rat g.c.a
  let u := rat g.c.b
  (Surf.ring s.n).map fun A =>
    let B := BandData.mk .axis true true A
    let P := Sail.project g f t a b A
    let S := Vane.Pane.mk (Outline.mask F g B s.l s.u P) (Vane.longitude P)
    let w := Quotes.toll r g pair B x P
    Sector.mk ⟨S,s.l,s.u,w B.flag,w (!B.flag),l,u⟩ P A g.ik

@[noinline] def build (D : Key → Node) (g : Base) (r : Rates)
    (ss : List Fence) (ts : List Track) : Journal.Book :=
  let main := ss.flatMap (panels (Outline.family D) g r (Forge.sheets r g))
  ⟨main,Travel.book D g r ts⟩


structure Hint where
  a : Key
  b : Key
  threshold : Int
  amount : Int

def prepare (b : Meter.Bucket) : Option Hint :=
  let r := b.price
  match r.caps with
  | [i,j] =>
    if 0 ≤ r.x ∧ r.x ≤ radix ∧ -radix ≤ min r.lon.a r.lon.b ∧
        max r.lon.a r.lon.b ≤ radix ∧ 0 ≤ i.2 ∧ 0 ≤ j.2 then
      let f := b.cut
      let q := if f.slope ≤ 0 then f.rent else max f.rent (upDiv (f.hi*f.slope) radix)
      some ⟨i.1,j.1,q,max 0 (f.hi-f.lo)⟩
    else none
  | _ => none

structure Slip where
  b : Meter.Bucket
  hint : Option Hint
  correct : hint = prepare b
  width : Int

structure Delta where
  sum : Meter.Grid
  kept : List Slip

def size (p : @& Coupon.Data) (z : @& Slip) :=
  match z.hint with
  | none => Coupon.width p z.b
  | some q =>
    if q.threshold ≤ (p.bounds.get q.a).lo ∧ q.threshold ≤ (p.bounds.get q.b).lo
      then q.amount else Coupon.width p z.b

def record (p : @& Coupon.Data) (s : Delta) (z : Slip) : Delta :=
  let w := size p z
  let sum := if z.width = w then s.sum
    else if z.width = 0 then z.b.entries.foldl (Bill.post w) s.sum
    else z.b.entries.foldl (Recall.post z.width w) s.sum
  if w = 0 then ⟨sum,s.kept⟩ else
    ⟨sum,(if z.width = w then z else {z with width := w}) :: s.kept⟩

def tagged (z : Recall.Item) : Slip :=
  ⟨z.b, prepare z.b, rfl, z.width⟩

@[noinline] def start (s : Recall.Delta) : Delta :=
  ⟨s.sum,s.kept.map tagged⟩

def cell (z : Slip) : Recall.Item := ⟨z.b,z.width⟩

@[noinline] def read (s : Delta) : Recall.Delta :=
  ⟨s.sum,s.kept.map cell⟩

@[noinline] def advance (s : Delta) (p : Meter.Grid) : Delta :=
  let y := s.kept.foldl (record (Coupon.ready p)) ⟨s.sum,[]⟩
  ⟨y.sum,y.kept.reverse⟩

@[noinline] def paid (s : Delta) (p : Axis → Rat) :=
  let v := advance s (Meter.series p)
  (tabulate fun i => Meter.decode (v.sum.get i),v)

structure State where
  bound : Index Rat
  main : Locker.Ledger
  aside : Delta

def enter (s : Tally.State) : State := ⟨s.bound,s.main,start s.aside⟩
def exit (s : State) : Tally.State := ⟨s.bound,s.main,read s.aside⟩

@[noinline] def tick (bank : Mint.Board) (l r : Rat) (w : Axis → Rat) (s : State) : State :=
  let m := s.bound.get
  let p := Mint.quote bank m
  let a := paid s.aside p.get
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let p' := Mint.quote bank u.get
  let z := Locker.step (Balance.pair p'.get w l r) s.main
  let v := Vault.select (fun i => min (m i) (z.1.get i)) u.get
  ⟨tabulate (fun i => Vault.round (v i)),z.2,a.2⟩

def stable (s t : State) := Current.axes.all fun i => s.bound.get i == t.bound.get i

def loop (bank : Mint.Board) (l r : Rat) (w : Axis → Rat)
    (s : State) : Nat → State × Bool
  | 0 => (s,false)
  | n+1 =>
    let a := loop bank l r w s n
    if a.2 then a else
      let b := tick bank l r w a.1
      (b,stable a.1 b)

@[noinline] def run (bank : Mint.Board) (l r : Rat) (w : Axis → Rat) (s : Tally.State) (n : Nat) :=
  exit (loop bank l r w (enter s) n).1

end N18.Radial.TinyNative.Delta.Meridian.Brisk
