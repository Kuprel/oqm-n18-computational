import N18.Radial.ChartTinyArchRiseMass
import N18.Radial.ChartTinyArchRiseModel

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
set_option maxRecDepth 6000

open Floe (Dilation splitY)

def northernBeam (r : TinyNative.Delta.Rates) (g : Base) (p : Arch.Directed.Pair)
    (B : Panel) (l u : ℚ) :=
  let b := directions B
  let v := Fjord.stretch g * u
  let P := positionAt g B l v
  let w := p.rate (Vane.longitude P)
  let z := rat P.z.a
  let d := Berth.settle Native.table (meters g B l v) w z
  Fjord.north l u z (rat P.z.b) 1 (basic g) (lead r g b l v) (follow r g b l v) d

theorem settle_irrel (P : Position) (g : Base) (b : BandData) (l u v : ℚ) (p : Values) (z : ℚ) :
    Berth.settle Native.table (P.mask Native.table g b l u) p z =
      Berth.settle Native.table (P.mask Native.table g b l v) p z := by
  simp only [Berth.settle,Berth.coins,Position.mask,make]

theorem north_eq (r : TinyNative.Delta.Rates) (g : Base) (p : Arch.Directed.Pair) (y : Plot)
    (h : (directions y.b).north = true) :
    retainAt Native.table r g p (parcel y) =
      [(northernBeam r g p y.b y.l y.u).block (aligned g y.b y.l y.u) y.l y.u] := by
  let b := directions y.b
  let z := Fjord.stretch g*y.u
  have hp : project g b.a.lon (b.shift y.l z) = sweepAt g b y.l z := rfl
  have he (L : Beam) :
      Sky.slim g b (sweepAt g b y.l z) y.l y.u
        (L.block ((sweepAt g b y.l z).mask Native.table g b y.l y.u) y.l y.u) =
      L.block (aligned g y.b y.l y.u) y.l y.u := by
    simp only [Sky.slim,Beam.block,aligned,refined,positionAt,sub_zero,b,z,directions,Position.mask,make]
  unfold b z at hp he
  simp only [retainAt,parcel,hold,tile,h,↓reduceIte,hp,Quotes.toll_eq,Forge.toll_eq,Berth.debit_eq,
    Outline.mask_eq,he,northernBeam,lead,follow,positionAt,meters,exposure]
  rw [settle_irrel _ _ _ _ y.u (Fjord.stretch g*y.u)]

theorem partner_eq (r : TinyNative.Delta.Rates) (g : Base) (p : Arch.Directed.Pair) (y : Plot)
    (h : (directions y.b).north ≠ true) :
    let b := directions y.b
    let L := Floe.ridge g b y.l y.u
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
        (y.u-f)
        (L.block ((sweepAt g (directions y.b) f (Fjord.stretch g*y.u)).mask Native.table g
          (directions y.b) 0 (y.u-f)) f y.u) =
      L.block (aligned g y.b f y.u) f y.u := by
    simp only [Sky.slim,Beam.block,aligned,refined,positionAt,sub_zero,directions,Position.mask,make]
  simp only [retainAt,parcel,hold,tile,h,Bool.false_eq_true,↓reduceIte,hp,hx,Floe.ridge,
    Quotes.toll_eq,Forge.toll_eq,Outline.mask_eq,lead,he]
  rfl

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
