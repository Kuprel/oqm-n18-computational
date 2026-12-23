import N18.Radial.ChartLatitudeMeridianMintRun
import N18.Radial.ChartMidMeridianSprout

namespace N18.Radial.TinyNative.Delta.Meridian.Pact
open Shifted Quick

/-- Associate each secondary interval with the dyadic angle exponent used
for its surface bound. -/
abbrev Piece := Meter.Bucket × Nat

structure Ledger where
  cells : List Meter.Bucket
  premiums : Index (List Int)

def premium (p : @& Shelf Bill.Line) (z : Piece) :=
  upDiv (max 0 (Bill.due z.1.price p)) (2^z.2)

def stamp (U : Cells) (zs : List Piece) (i : Axis) : List Int :=
  if 0 < i.1.val ∧ i.1.val < 9 then
    let p := Bill.ready (Meter.series (U i))
    zs.map (premium p)
  else []

@[noinline] def ledger (U : Cells) (zs : List Piece) : Ledger :=
  ⟨zs.map Prod.fst,tabulate (stamp U zs)⟩

def expenses : List Int → List Int → Int → Int
  | a::as,b::bs,acc => expenses as bs (acc+a*b)
  | _,_,acc => acc

@[noinline] def widths (s : Ledger) (p : Axis → Rat) :=
  s.cells.map (Coupon.width (Coupon.ready (Meter.series p)))

def direct (U : Cells) (s : Ledger) (w : List Int) (m p : Axis → Rat) (i : Axis) :=
  if 0 < i.1.val ∧ i.1.val < 9 then
    let x := TinyNative.sum fun j => if j.1.val < 9 then U i j * m j else 0
    let y := Meter.decode (expenses (s.premiums.get i) w 0)
    min (p i) (x + y)
  else p i

@[noinline] def refinePrices (U : Cells) (s : Ledger) (u m p : Axis → Rat) :=
  let ws := widths s u
  tabulate (direct U s ws m p)

@[noinline] def tick (U : Cells) (bank : Mint.Board) (z : Ledger)
    (l r : Rat) (w : Axis → Rat) (s : Tally.State) : Tally.State :=
  let m := s.bound.get
  let p := Mint.quote bank m
  let a := Recall.step s.aside p.get
  let u := tabulate (Vault.select m (fun i => min (m i) (a.1.get i)))
  let p' := refinePrices U z p.get u.get (Mint.quote bank u.get).get
  let t := Locker.step (Balance.pair p'.get w l r) s.main
  let v := Vault.select (fun i => min (m i) (t.1.get i)) u.get
  ⟨tabulate (fun i => Vault.round (v i)),t.2,a.2⟩

end N18.Radial.TinyNative.Delta.Meridian.Pact
