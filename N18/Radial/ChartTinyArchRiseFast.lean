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
set_option maxRecDepth 5000

open Ribbon (Fan tiles marks marks_eq)

def strip (f : Fan) (g : Base) (q : ℚ) (a : Corridor) :=
  a.spans.flatMap fun s =>
    let v := Strata.prepare g ⟨a.k,a.b,a.pos,TinyNative.Delta.arc 0 0⟩ s.l (q*s.u)
    (marks f a.b s.n).map fun w =>
      Ketch.tile g v ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩

def board (f : Fan) (d : Desk) :=
  d.lanes.flatMap (strip f d.frame (Fjord.stretch d.frame))

theorem tile_eq (g : Base) (q : ℚ) (y : Parcel) :
    Ketch.tile g (Strata.prepare g y.b y.l (q*y.u)) y = Rise.tile q g y := by
  simp only [Ketch.tile,Strata.position_eq,Rise.tile]
  split <;> rfl

theorem strip_eq (f : Fan) (g : Base) (q : ℚ) (a : Corridor) :
    strip f g q a = (tiles f a).map (Rise.tile q g) := by
  have h (s : Fence) (w : Arc) :
      Ketch.tile g (Strata.prepare g ⟨a.k,a.b,a.pos,TinyNative.Delta.arc 0 0⟩ s.l (q*s.u)) ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩ =
        Rise.tile q g ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩ :=
    tile_eq g q ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩
  simp only [strip,tiles,marks_eq,List.map_flatMap,List.map_map,Function.comp_def,h]

theorem board_eq (f : Fan) (d : Desk) :
    board f d = (d.lanes.flatMap (tiles f)).map (Rise.tile (Fjord.stretch d.frame) d.frame) := by
  simp only [board,List.map_flatMap,funext (strip_eq _ _ _)]

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
