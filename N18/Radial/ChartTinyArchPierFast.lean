import N18.Radial.ChartTinyArchPierGuard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Berth
open TinyNative.Delta.Quick

theorem debit_eq (D : TinyNative.Key → TinyNative.Node) (e : Envelope) (p : Arch.Directed.Pair)
    (y : Fast.Word) (l : ℚ) :
    Pier.debit D e p (Inlet.ledger p) y l = settle D e (p.rate y) l := by
  simp only [Pier.debit,Inlet.charge_eq,Breeze.charge_eq,settle,coins]

theorem fast_row (D : TinyNative.Key → TinyNative.Node) (r : TinyNative.Delta.Rates) (g : Base)
    (p : Arch.Directed.Pair) (y : Parcel) :
    Pier.retain D r g p (Inlet.ledger p) (Forge.sheets r g) (Outline.family D) (Sky.tile g y) =
      Berth.retainAt D r g p y.b y.l y.u := by
  have hp : project g y.b.a.lon (y.b.shift y.l y.u) = sweepAt g y.b y.l y.u := rfl
  by_cases h : y.b.north
  · simp only [Pier.retain,Sky.tile,Berth.retainAt,Lumen.slim,chartAt,segmentAt,firstY,
      h,↓reduceIte,hp,List.map_cons,List.map_nil,Forge.toll_eq,
      debit_eq,Outline.mask_eq,evaluate,lead,follow]
    rfl
  rw [show Pier.retain D r g p (Inlet.ledger p) (Forge.sheets r g) (Outline.family D) (Sky.tile g y) =
      Sky.retain D r g p (Forge.sheets r g) (Outline.family D) (Sky.tile g y) by
        simp only [Pier.retain,Sky.retain,Sky.tile,h,Bool.false_eq_true,↓reduceIte]]
  rw [Sky.retain_eq,Breeze.retain_eq]
  simp only [TinyNative.Delta.Directed.retainAt,Berth.retainAt,chartAt,
    TinyNative.Delta.retain,segmentAt,h,Bool.false_eq_true,↓reduceIte]

end Berth
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
