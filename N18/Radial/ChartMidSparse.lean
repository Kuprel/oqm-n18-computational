import N18.Radial.ChartMidTrailing

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open N18.Radial.Fast (at4 save4 cache keep)

namespace Sparse
open Shelf (Arc Guide AxisTree faceChoices tests labels guide)

def reduced (w : Site) : Focus :=
  let p := Raster.ofSite w
  ⟨p,Trailing.prepare (p.axis.get true),Trailing.prepare (p.axis.get false)⟩

theorem take_eq (w : Site) (x y : Arc) (R : Fast.Four Role) :
    Docket.take (reduced w) x y R = Docket.take (focus w) x y R := by
  simp only [Docket.take,reduced,focus,Trailing.tables_eq]

theorem faces_eq (w : Site) (x y : Arc) :
    faceChoices (reduced w) x y = faceChoices (focus w) x y := rfl

theorem joined_eq (J : Guide) (w : Site) (x y : Arc) :
    Docket.joined J (reduced w) x y = Docket.joined J (focus w) x y := by
  simp only [Docket.joined,take_eq,faces_eq]
  rfl

theorem tests_eq (w : Site) (x y : Arc) :
    tests (reduced w) x y = tests (focus w) x y := rfl

theorem fold_eq (J : Guide) (w : Site) (n : ℕ) (x y : AxisTree) :
    Docket.fold J (reduced w) n x y = Docket.fold J (focus w) n x y := by
  induction n generalizing x y with
  | zero => simp only [Docket.fold,joined_eq]
  | succ n ih => simp only [Docket.fold,tests_eq,joined_eq,ih]

theorem card_eq (J : Guide) (w : Site) (n : ℕ) (x y : AxisTree) :
    Docket.card J (reduced w) n x y = Docket.card J (focus w) n x y := by
  simp only [Docket.card,fold_eq]

def board (G : Layout) (w : Site) (n : ℕ) : Quilt.Boxes G :=
  let U := reduced w
  let C := labels
  let ys := cache fun k : Fin G.cols => Shelf.grow n (Quilt.phi G k.val) (Quilt.phi G (k.val+1))
  keep fun i =>
    let J := guide C i
    cache fun j =>
      let x := Shelf.grow n (Quilt.alpha G i j.val) (Quilt.alpha G i (j.val+1))
      cache fun k => Docket.card J U n x (ys.get k)

theorem board_eq (G : Layout) (w : Site) (n : ℕ) :
    board G w n = Docket.board G w n := by
  simp only [board,Docket.board,card_eq]

def batch (w : Site) (n : ℕ) (G : Layout) (L : List (Tape.Request G)) :=
  let X := board G w n
  let g := Shelf.geometry Shelf.labels w
  let V := Shelf.fences G
  let Y := Tape.rows X
  Quilt.ready X && L.all fun r => Sprint.travel Turbo.basis V g Y r.margin r.high r.low r.stages

theorem batch_ok {G : Layout} {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ}
    (hn : n ≤ 5) {L : List (Tape.Request G)}
    (h : batch w n G L) : Tape.complete w L := by
  apply Sprint.batch_ok hw ht hn
  simpa only [batch,board_eq,Sprint.batch] using h

end Sparse

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
