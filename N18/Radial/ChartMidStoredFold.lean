import N18.Radial.ChartMidStored

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open N18.Radial.Fast (at4 save4 cache keep)

namespace Stored
open Shelf (Guide ends tickets faceChoices limitsFor limits tests labels guide)

def take (U : Focus) (x y : SpanArc) (R : Fast.Four Role) : Fast.Four Matrix9 :=
  let E := ends x.band y.band
  if E.fits 2048 then Twin.tables U.a U.b x.k2.get y.k2.get (cache Rule.rule2.masses) R else
  if E.fits 256 then Twin.tables U.a U.b x.k3.get y.k3.get (cache Rule.rule3.masses) R else
  if E.fits 64 then Twin.tables U.a U.b x.k4.get y.k4.get (cache Rule.rule4.masses) R else
  if E.fits 32 then Twin.tables U.a U.b x.k5.get y.k5.get (cache Rule.rule5.masses) R else
    Twin.tables U.a U.b x.k7.get y.k7.get (cache Rule.rule7.masses) R

theorem take_eq (U : Focus) (x y : SpanArc) (R : Fast.Four Role) :
    take U x y R = Duet.take U x.view y.view R := rfl

def joined (J : Guide) (U : Focus) (x y : SpanArc) :=
  let c := at4 (faceChoices U x.band y.band)
  let t := take U x y (tickets J c)
  let f := limitsFor U.field x.band y.band
  save4 fun p =>
    let h := limits U.field x.band f p (c p)
    Summary.mk (at4 t p) h.low h.high

theorem joined_eq (J : Guide) (U : Focus) (x y : SpanArc) :
    joined J U x y = Duet.joined J U x.view y.view := by
  simp only [joined,Duet.joined,take_eq]
  rfl

theorem tests_eq (U : Focus) (x y : SpanArc) :
    tests U x.view y.view = tests U x.band y.band := rfl

def fold (J : Guide) (U : Focus) : ℕ → Fork → Fork → Fast.Four Summary
  | 0,x,y => joined J U x.root y.root
  | n+1,x,y =>
    if tests U x.root.band y.root.band then
      pairGroup
        (pairGroup (fold J U n x.lower y.lower) (fold J U n x.lower y.upper))
        (pairGroup (fold J U n x.upper y.lower) (fold J U n x.upper y.upper))
    else joined J U x.root y.root

theorem fold_eq (J : Guide) (U : Focus) (n : ℕ) (x y : Fork) :
    fold J U n x y = Duet.fold J U n x.expand y.expand := by
  induction n generalizing x y with
  | zero => simp only [fold,Duet.fold,expand_root,joined_eq]
  | succ n ih => simp only [fold,Duet.fold,expand_root,expand_lower,expand_upper,tests_eq,joined_eq,ih]

def card (J : Guide) (U : Focus) (n : ℕ) (x y : Fork) : Quilt.ChartBox :=
  let E := ends x.root.band y.root.band
  let D := fold J U n x y
  let h := E.fits 16 && decide (∀ s : Fast.Pair, inRange E.areaI (at4 D s).matrix)
  let a := x.root.band.left
  let b := x.root.band.right
  let c := y.root.band.left
  let d := y.root.band.right
  ⟨h,save4 fun s => ⟨corners (at4 J s) a b c d,at4 D s,E.areaI,Edges.drift E.c E.d⟩⟩

theorem card_eq (J : Guide) (U : Focus) (n : ℕ) (x y : Fork) :
    card J U n x y = Duet.card J U n x.expand y.expand := by
  simp only [card,Duet.card,expand_root,fold_eq]
  rfl

def board (G : Layout) (w : Site) (n : ℕ) : Quilt.Boxes G :=
  let U := Duet.reduced w
  let C := labels
  let ys := cache fun k : Fin G.cols => grow n (Quilt.phi G k.val) (Quilt.phi G (k.val+1))
  keep fun i =>
    let J := guide C i
    cache fun j =>
      let x := grow n (Quilt.alpha G i j.val) (Quilt.alpha G i (j.val+1))
      cache fun k => card J U n x (ys.get k)

theorem board_eq (G : Layout) (w : Site) (n : ℕ) :
    board G w n = Duet.board G w n := by
  simp only [board,Duet.board,Fast.cache_ok,card_eq,expand_grow]

def batch (w : Site) (n : ℕ) (G : Layout) (L : List (Tape.Request G)) :=
  let X := board G w n
  let g := Shelf.geometry Shelf.labels w
  let V := Shelf.fences G
  let Y := Tape.rows X
  Quilt.ready X && L.all fun r => Sprint.travel Turbo.basis V g Y r.margin r.high r.low r.stages

theorem batch_ok {G : Layout} {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ}
    (hn : n ≤ 5) {L : List (Tape.Request G)}
    (h : batch w n G L) : Tape.complete w L := by
  apply Duet.batch_ok hw ht hn
  simpa only [batch,board_eq,Duet.batch] using h

end Stored

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
