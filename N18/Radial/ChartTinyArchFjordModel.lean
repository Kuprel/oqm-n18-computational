import N18.Radial.ChartTinyArchFjordNorth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe

open TinyNative.Delta.Quick

def retainAt (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base)
    (p : Arch.Directed.Pair) (y : Parcel) :=
  Fjord.retain (Fjord.stretch g) D r g p (Inlet.ledger p) (Forge.sheets r g) (Outline.family D)
    (Fjord.tile (Fjord.stretch g) g y)

def retained (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base)
    (p : Arch.Directed.Pair) (gs : List Corridor) :=
  (gs.flatMap Corridor.parcels).flatMap (retainAt D r g p)

def guard (s : ℚ) (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base)
    (p : Arch.Directed.Pair) (v : Values) (y : Parcel) :=
  Cloud.fixed s (Fjord.tile (Fjord.stretch g) g y) || (sift (retainAt D r g p y) v).isEmpty

theorem north_eq (r : TinyNative.Delta.Rates) (g : Base) (p : Arch.Directed.Pair) (y : Plot)
    (h : (directions y.b).north = true) :
    retainAt Native.table r g p (parcel y) =
      [Lumen.replace g (directions y.b) y.l y.u
        (evaluate Native.table r g (p.rate (Vane.longitude (positionAt g y.b y.l y.u)))
          (directions y.b) y.l y.u)] := by
  let b := directions y.b
  have hp : project g b.a.lon (b.shift y.l y.u) = sweepAt g b y.l y.u := rfl
  unfold b at hp
  simp only [retainAt,parcel,Fjord.retain,Fjord.tile,Sky.tile,h,↓reduceIte,hp,
    Quotes.toll_eq,Forge.toll_eq,Berth.debit_eq,Outline.mask_eq,evaluate,lead,follow,positionAt]
  rfl

theorem partner_eq (r : TinyNative.Delta.Rates) (g : Base) (p : Arch.Directed.Pair) (y : Plot)
    (h : (directions y.b).north ≠ true) :
    let b := directions y.b
    let L := ridge g b y.l y.u
    let f := L.breakpoint y.l y.u
    let R := L.times (lead r g b y.l (Fjord.stretch g*y.u))
    retainAt Native.table r g p (parcel y) =
      if f < y.u then [R.block (aligned g y.b f y.u) f y.u] else [] := by
  let b := directions y.b
  let z := Fjord.stretch g*y.u
  have hp : project g b.a.lon (b.shift y.l z) = sweepAt g b y.l z := rfl
  have hx (f : ℚ) :
      (if f = y.l then sweepAt g b y.l z else sweepAt g b f z) = sweepAt g b f z := by
    split
    · next e => rw [e]
    rfl
  unfold z b at hp hx
  have he (L : Beam) (f : ℚ) :
      Sky.slim g (directions y.b) (sweepAt g (directions y.b) f (Fjord.stretch g*y.u)) 0
        (Fjord.stretch g*(y.u-f))
        (L.block ((sweepAt g (directions y.b) f (Fjord.stretch g*y.u)).mask Native.table g
          (directions y.b) 0 (Fjord.stretch g*(y.u-f))) f y.u) =
      L.block (aligned g y.b f y.u) f y.u := by
    simp only [Sky.slim,Beam.block,aligned,refined,positionAt,width,sub_zero,directions,Position.mask,make]
  simp only [retainAt,parcel,Fjord.retain,Fjord.tile,h,Bool.false_eq_true,↓reduceIte,hp,hx,ridge,
    Quotes.toll_eq,Forge.toll_eq,Outline.mask_eq,lead,he]
  rfl

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
