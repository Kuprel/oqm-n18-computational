import N18.Radial.ChartMidOrbitProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open N18.Radial.Fast (cache keep)

namespace Compass
open Shelf (labels guide)

def board (G : Layout) (w : Site) (n : ℕ) : Quilt.Boxes G :=
  let U := Duet.reduced w
  let C := labels
  let ys := cache fun k : Fin G.cols => Stations.build weights n (Quilt.phi G k.val) (Quilt.phi G (k.val+1))
  keep fun i =>
    let J := guide C i
    cache fun j =>
      let x := Stations.build weights n (Quilt.alpha G i j.val) (Quilt.alpha G i (j.val+1))
      cache fun k => card J U n x (ys.get k)

theorem board_eq (G : Layout) (w : Site) (n : ℕ) :
    board G w n = Radii.board G w n := by
  simp only [board,Radii.board,Fast.cache_ok,card_eq,build_eq]

def batch (w : Site) (n : ℕ) (G : Layout) (L : List (Tape.Request G)) :=
  let X := board G w n
  let g := Shelf.geometry Shelf.labels w
  let V := Shelf.fences G
  let Y := Tape.rows X
  Quilt.ready X && L.all fun r => Sprint.travel Turbo.basis V g Y r.margin r.high r.low r.stages

theorem batch_ok {G : Layout} {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ}
    (hn : n ≤ 5) {L : List (Tape.Request G)}
    (h : batch w n G L) : Tape.complete w L := by
  apply Radii.batch_ok hw ht hn
  simpa only [batch,board_eq,Radii.batch] using h

end Compass

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
