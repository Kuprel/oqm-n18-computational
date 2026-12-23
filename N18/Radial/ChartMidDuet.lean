import N18.Radial.ChartMidTwinProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open N18.Radial.Fast (at4 save4 cache keep)

namespace Duet
open Shelf (Arc Guide AxisTree ends tickets faceChoices limitsFor limits tests labels guide)

def reduced (w : Site) : Focus :=
  let p := Raster.ofSite w
  ⟨p,Trailing.prepare (p.axis.get true),Trailing.prepare (p.axis.get false)⟩

def take (U : Focus) (x y : Arc) (R : Fast.Four Role) : Fast.Four Matrix9 :=
  let E := ends x y
  if E.fits 2048 then Twin.tables U.a U.b x.k2 y.k2 (cache Rule.rule2.masses) R else
  if E.fits 256 then Twin.tables U.a U.b x.k3 y.k3 (cache Rule.rule3.masses) R else
  if E.fits 64 then Twin.tables U.a U.b x.k4 y.k4 (cache Rule.rule4.masses) R else
  if E.fits 32 then Twin.tables U.a U.b x.k5 y.k5 (cache Rule.rule5.masses) R else
    Twin.tables U.a U.b x.k7 y.k7 (cache Rule.rule7.masses) R

theorem take_eq (w : Site) (x y : Arc) (R : Fast.Four Role) :
    take (reduced w) x y R = Docket.take (focus w) x y R := by
  simp only [take,Docket.take,reduced,focus,Twin.tables_eq,Blaze.tables_eq]

theorem faces_eq (w : Site) (x y : Arc) :
    faceChoices (reduced w) x y = faceChoices (focus w) x y := rfl

def joined (J : Guide) (U : Focus) (x y : Arc) :=
  let c := at4 (faceChoices U x y)
  let t := take U x y (tickets J c)
  let f := limitsFor U.field x y
  save4 fun p =>
    let h := limits U.field x f p (c p)
    Summary.mk (at4 t p) h.low h.high

theorem joined_eq (J : Guide) (w : Site) (x y : Arc) :
    joined J (reduced w) x y = Docket.joined J (focus w) x y := by
  simp only [joined,Docket.joined,take_eq,faces_eq]
  rfl

theorem tests_eq (w : Site) (x y : Arc) :
    tests (reduced w) x y = tests (focus w) x y := rfl

def fold (J : Guide) (U : Focus) : ℕ → AxisTree → AxisTree → Fast.Four Summary
  | 0,x,y => joined J U x.root y.root
  | n+1,x,y =>
    if tests U x.root y.root then
      pairGroup
        (pairGroup (fold J U n x.lower y.lower) (fold J U n x.lower y.upper))
        (pairGroup (fold J U n x.upper y.lower) (fold J U n x.upper y.upper))
    else joined J U x.root y.root

theorem fold_eq (J : Guide) (w : Site) (n : ℕ) (x y : AxisTree) :
    fold J (reduced w) n x y = Docket.fold J (focus w) n x y := by
  induction n generalizing x y with
  | zero => simp only [fold,Docket.fold,joined_eq]
  | succ n ih => simp only [fold,Docket.fold,tests_eq,joined_eq,ih]

def card (J : Guide) (U : Focus) (n : ℕ) (x y : AxisTree) : Quilt.ChartBox :=
  let E := ends x.root y.root
  let D := fold J U n x y
  let h := E.fits 16 && decide (∀ s : Fast.Pair, inRange E.areaI (at4 D s).matrix)
  let a := x.root.left
  let b := x.root.right
  let c := y.root.left
  let d := y.root.right
  ⟨h,save4 fun s => ⟨corners (at4 J s) a b c d,at4 D s,E.areaI,Edges.drift E.c E.d⟩⟩

theorem card_eq (J : Guide) (w : Site) (n : ℕ) (x y : AxisTree) :
    card J (reduced w) n x y = Docket.card J (focus w) n x y := by
  simp only [card,Docket.card,fold_eq]

def board (G : Layout) (w : Site) (n : ℕ) : Quilt.Boxes G :=
  let U := reduced w
  let C := labels
  let ys := cache fun k : Fin G.cols => Shelf.grow n (Quilt.phi G k.val) (Quilt.phi G (k.val+1))
  keep fun i =>
    let J := guide C i
    cache fun j =>
      let x := Shelf.grow n (Quilt.alpha G i j.val) (Quilt.alpha G i (j.val+1))
      cache fun k => card J U n x (ys.get k)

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

end Duet

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
