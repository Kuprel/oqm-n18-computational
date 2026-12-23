import N18.Radial.ChartTinyArchRiseBase

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

open Floe (Dilation ridge splitY discard larger)

def tile (q : ℚ) (g : Base) (y : Parcel) : Sky.Tile :=
  let b := y.b
  let x := b.shift y.l (q*y.u)
  let P := project g b.a.lon x
  if b.north then ⟨y,x,P,⟨0,0⟩,y.l⟩ else
    let L := Fjord.ridge g b x P
    ⟨y,x,P,L,L.breakpoint y.l y.u⟩

def hold (q : Rat) (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base) (p : TinyNative.Delta.Directed.Pair) (R : Inlet.Ledger)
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
    let L := Fjord.north l u z (rat P.z.b) 1 (basic g)
      (Quotes.toll r g pair b x P b.flag) (Quotes.toll r g pair b x P (!b.flag)) v
    [Sky.slim g b P l u (L.block e l u)]
  else
    let f := t.f
    if f < u then
      let R := if f = l then P else sweepAt g b f (q*u)
      let w := u-f
      let e := Outline.mask F g b 0 w R
      [Sky.slim g b R 0 w ((t.L.times (Quotes.toll r g pair b x P b.flag)).block e f u)]
    else []

open TinyNative.Delta.Quick

def retainAt (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base)
    (p : Arch.Directed.Pair) (y : Parcel) :=
  hold (Fjord.stretch g) D r g p (Inlet.ledger p) (Forge.sheets r g) (Outline.family D)
    (tile (Fjord.stretch g) g y)

def retained (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base)
    (p : Arch.Directed.Pair) (gs : List Corridor) :=
  (gs.flatMap Corridor.parcels).flatMap (retainAt D r g p)

def guard (s : ℚ) (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base)
    (p : Arch.Directed.Pair) (v : Values) (y : Parcel) :=
  Cloud.fixed s (tile (Fjord.stretch g) g y) || (sift (retainAt D r g p y) v).isEmpty

theorem retain_eq (q : ℚ) (D : TinyNative.Key → TinyNative.Node)
    (r : TinyNative.Delta.Rates) (g : Base) (p : TinyNative.Delta.Directed.Pair)
    (R : Inlet.Ledger) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family) :
    Loft.retain q D (PairedRates.prepare r) g p R pair (Punt.family F) =
      hold q D r g p R pair F := by
  funext t
  simp only [Loft.retain,Yard.mask_eq,Yard.north_eq,Punt.value_eq,Mast.mask_eq,
    Mast.sharper_debit,Mast.sharper_block,PairedRates.toll_eq,hold]

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
