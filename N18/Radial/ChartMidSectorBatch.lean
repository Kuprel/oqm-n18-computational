import N18.Radial.ChartMidSectorProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open N18.Radial.Fast (at4 save4 cache keep)

namespace Radii
open Shelf (Guide ends tickets faceChoices labels guide toSpan)
open Stored (SpanArc take Fork)

def joined (J : Guide) (U : Focus) (x y : SpanArc) :=
  let c := at4 (faceChoices U x.band y.band)
  let t := take U x y (tickets J c)
  let f := Sector.fields U.field (edge x.band) (edge y.band)
  save4 fun p =>
    let h := toSpan (Sector.settle U.field (edge x.band) f p (c p))
    Summary.mk (at4 t p) h.low h.high

theorem joined_eq (J : Guide) (U : Focus) (x y : SpanArc) :
    joined J U x y = Stored.joined J U x y := by
  simp only [joined,Stored.joined,limits_eq]

def crosses (U : Focus) (x y : Shelf.Arc) :=
  Sector.tests U.a.axis U.b.axis (edge x) (edge y)

theorem crosses_eq (U : Focus) (x y : Shelf.Arc) :
    crosses U x y = Shelf.tests U x y := tests_eq _ _ _

def fold (J : Guide) (U : Focus) : ℕ → Fork → Fork → Fast.Four Summary
  | 0,x,y => joined J U x.root y.root
  | n+1,x,y =>
    if crosses U x.root.band y.root.band then
      pairGroup
        (pairGroup (fold J U n x.lower y.lower) (fold J U n x.lower y.upper))
        (pairGroup (fold J U n x.upper y.lower) (fold J U n x.upper y.upper))
    else joined J U x.root y.root

theorem fold_eq (J : Guide) (U : Focus) (n : ℕ) (x y : Fork) :
    fold J U n x y = Stored.fold J U n x y := by
  induction n generalizing x y with
  | zero => simp only [fold,Stored.fold,joined_eq]
  | succ n ih => simp only [fold,Stored.fold,crosses_eq,joined_eq,ih]

def card (J : Guide) (U : Focus) (n : ℕ) (x y : Fork) : Quilt.ChartBox :=
  let E := ends x.root.band y.root.band
  let D := fold J U n x y
  let h := E.fits 16 && decide (∀ s : Fast.Pair, Sector.admissible E.areaI (at4 D s).matrix)
  let a := x.root.band.left
  let b := x.root.band.right
  let c := y.root.band.left
  let d := y.root.band.right
  ⟨h,save4 fun s => ⟨corners (at4 J s) a b c d,at4 D s,E.areaI,Edges.drift E.c E.d⟩⟩

theorem card_eq (J : Guide) (U : Focus) (n : ℕ) (x y : Fork) :
    card J U n x y = Stored.card J U n x y := by
  simp only [card,Stored.card,admissible_eq,fold_eq]

def board (G : Layout) (w : Site) (n : ℕ) : Quilt.Boxes G :=
  let U := Duet.reduced w
  let C := labels
  let ys := cache fun k : Fin G.cols => Stored.grow n (Quilt.phi G k.val) (Quilt.phi G (k.val+1))
  keep fun i =>
    let J := guide C i
    cache fun j =>
      let x := Stored.grow n (Quilt.alpha G i j.val) (Quilt.alpha G i (j.val+1))
      cache fun k => card J U n x (ys.get k)

theorem board_eq (G : Layout) (w : Site) (n : ℕ) :
    board G w n = Stored.board G w n := by
  simp only [board,Stored.board,card_eq]

def batch (w : Site) (n : ℕ) (G : Layout) (L : List (Tape.Request G)) :=
  let X := board G w n
  let g := Shelf.geometry Shelf.labels w
  let V := Shelf.fences G
  let Y := Tape.rows X
  Quilt.ready X && L.all fun r => Sprint.travel Turbo.basis V g Y r.margin r.high r.low r.stages

theorem batch_ok {G : Layout} {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ}
    (hn : n ≤ 5) {L : List (Tape.Request G)}
    (h : batch w n G L) : Tape.complete w L := by
  apply Stored.batch_ok hw ht hn
  simpa only [batch,board_eq,Stored.batch] using h

end Radii

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
