import N18.Radial.ChartTinyArchFineEnvelope

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Floe
open Quick

def stretchTile (t : Sky.Tile) : Sky.Tile := {t with y := {t.y with u := t.f+1}}

theorem stretchTile_eq (F : Outline.Family) (a : Base) (t : Sky.Tile) :
    Fjord.loss (Fjord.stretch a) F a (stretchTile t) = fineLoss F a t := by
  simp [Fjord.loss,stretchTile,fineLoss]

def fineFront (x : TinyNative.Delta.Directed.Wind) (a : Base) (ts : List Sky.Tile) :=
  Moor.front (x.withRow a []) (ts.map stretchTile)

def atBest (x : TinyNative.Delta.Directed.Wind) (v : Range) (ts : List Sky.Tile) :=
  dominant (fineFront x (lowerHalf v).baseFrame ts) (fineFront x (upperHalf v).baseFrame ts)

theorem fineFront_eq (x : TinyNative.Delta.Directed.Wind) (a : Base) (ts : List Parcel) :
    fineFront x a (Fjord.board x.desk.frame ts) =
      Shade.prepared x.raw (finePanels x.desk.nodes x.desk.frame a ts) := by
  rw [fineFront,Moor.front_eq,← Shade.prepare_eq]
  simp only [Fjord.front,TinyNative.Delta.Directed.Wind.withRow,
    Port.prepare,Port.choose,Port.quote_eq,Shade.prepare,Shade.choose,
    finePanels,List.flatMap_map,stretchTile_eq]

theorem atBest_eq (x : TinyNative.Delta.Directed.Wind) (v : Range) (ts : List Parcel) :
    atBest x v (Fjord.board x.desk.frame ts) =
      dominant (Shade.prepared x.raw
        (finePanels x.desk.nodes x.desk.frame (lowerHalf v).baseFrame ts))
        (Shade.prepared x.raw
          (finePanels x.desk.nodes x.desk.frame (upperHalf v).baseFrame ts)) := by
  rw [atBest,fineFront_eq,fineFront_eq]

end Floe
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
