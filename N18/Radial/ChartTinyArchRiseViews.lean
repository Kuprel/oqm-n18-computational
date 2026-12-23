import N18.Radial.ChartTinyArchRiseFast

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

open Ribbon (Fan tiles)

theorem loss_eq (F : Punt.Family) (g : Base) (q w : ℚ) (g' : Base) (y : Parcel) :
    Barge.loss F g q (Rise.tile w g' y) = Barge.loss F g q (Fjord.tile w g' y) := by
  simp only [Barge.loss,Rise.tile,Fjord.tile,Sky.tile]
  split <;> rfl

theorem prepay_eq (x : TinyNative.Delta.Directed.Wind) (f : Range) (fan : Fan) :
    TugCheck.prepay x f (board fan x.desk) =
      Floe.atBest x f (Fjord.board x.desk.frame (x.desk.lanes.flatMap (tiles fan))) := by
  rw [← TugCheck.prepay_eq]
  simp only [board_eq,TugCheck.prepay,Fjord.board,Barge.prepay,List.flatMap_map,
    loss_eq]

def rows (s : ℚ) (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) :=
  ts.map fun y => Cloud.Cache.mk (Cloud.fixed s (tile (Fjord.stretch d.frame) d.frame y))
    (Rise.retainAt d.nodes d.rates d.frame p y)

theorem view_eq (s : ℚ) (fan : Fan) (d : Desk) (p : Arch.Directed.Pair) :
    Spray.view s (Loft.layers (PairedRates.prepare d.rates) d p (board fan d)) =
      rows s d p (d.lanes.flatMap (tiles fan)) := by
  simp only [Spray.view,Loft.layers,board_eq,rows,List.map_map,Function.comp_def,Rise.retain_eq,
    Rise.retainAt]

open Arch.Directed Cap.FastCheck

def stock (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) :=
  (ts.flatMap (Rise.retainAt d.nodes d.rates d.frame p)).map Quick.pack

def tested (s : ℚ) (d : Desk) (ts : List Parcel) (p : Arch.Directed.Pair) (zs : List Clip) :=
  ts.all (Rise.guard s d.nodes d.rates d.frame p (Lee.cap d zs))

theorem stock_eq (s : ℚ) (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) :
    Cloud.stock (rows s d p ts) = stock d p ts := by
  simp only [Cloud.stock,rows,stock,List.flatMap_map]
  exact congrArg (fun f => List.map f _) (funext Outline.pack_eq)

theorem tested_eq (s : ℚ) (d : Desk) (p : Arch.Directed.Pair) (ts : List Parcel) (zs : List Clip) :
    Cloud.tested d (rows s d p ts) zs = tested s d ts p zs := by
  simp only [Cloud.tested,rows,List.all_map,Function.comp_def,
    tested]
  rfl



theorem guard_eq (s : ℚ) (d : Desk) (p : TinyNative.Delta.Directed.Pair) (ts : List Parcel) (U : Cells)
    (ys : List Clip) :
    Cloud.tested {d with kernel := U} (rows s d p ts) ys =
      Rise.tested s {d with kernel := U} ts p ys :=
  Rise.tested_eq s {d with kernel := U} p ts ys

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
