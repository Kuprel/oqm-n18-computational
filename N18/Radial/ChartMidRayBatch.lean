import N18.Radial.ChartMidRay
import N18.Radial.ChartMidStripeProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open N18.Radial.Fast (cache keep)

namespace Rays
open Shelf (labels guide)

theorem take_eq (r : Stations.Rules) (U : Orbit.Aim) (x y : Stations.Band)
    (R : Fast.Four Role) :
    Ray.take r U x y R = Orbit.take r U x y R := by
  simp only [Ray.take,Orbit.take,Stripe.tables_eq]

theorem joined_eq (r : Stations.Rules) (J : Shelf.Guide) (U : Orbit.Aim)
    (x y : Stations.Band) :
    Ray.joined r J U x y = Orbit.joined r J U x y := by
  simp only [Ray.joined,Orbit.joined,take_eq]

theorem fold_eq (r : Stations.Rules) (J : Shelf.Guide) (U : Orbit.Aim)
    (n : ℕ) (x y : Stations.Tree) :
    Ray.fold r J U n x y = Orbit.fold r J U n x y := by
  induction n generalizing x y with
  | zero => simp only [Ray.fold,Orbit.fold,joined_eq]
  | succ n ih => simp only [Ray.fold,Orbit.fold,joined_eq,ih]

def card (J : Shelf.Guide) (U : Focus) (n : ℕ) (x y : Stations.Tree) : Quilt.ChartBox :=
  let t := Ray.card Compass.weights J (Compass.aim U) n x y
  ⟨t.1,t.2⟩

theorem card_eq (J : Shelf.Guide) (U : Focus) (n : ℕ) (x y : Stations.Tree) :
    card J U n x y = Compass.card J U n x y := by
  simp only [card,Compass.card,Ray.card,Orbit.card,fold_eq]

def board (G : Layout) (w : Site) (n : ℕ) : Quilt.Boxes G :=
  let U := Duet.reduced w
  let C := labels
  let ys := cache fun k : Fin G.cols => Stations.build Compass.weights n (Quilt.phi G k.val) (Quilt.phi G (k.val+1))
  keep fun i =>
    let J := guide C i
    cache fun j =>
      let x := Stations.build Compass.weights n (Quilt.alpha G i j.val) (Quilt.alpha G i (j.val+1))
      cache fun k => card J U n x (ys.get k)

theorem board_eq (G : Layout) (w : Site) (n : ℕ) :
    board G w n = Compass.board G w n := by
  simp only [board,Compass.board,card_eq]

def batch (w : Site) (n : ℕ) (G : Layout) (L : List (Tape.Request G)) :=
  let X := board G w n
  let g := Shelf.geometry Shelf.labels w
  let V := Shelf.fences G
  let Y := Tape.rows X
  Quilt.ready X && L.all fun r => Sprint.travel Turbo.basis V g Y r.margin r.high r.low r.stages

theorem batch_ok {G : Layout} {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ}
    (hn : n ≤ 5) {L : List (Tape.Request G)}
    (h : batch w n G L) : Tape.complete w L := by
  apply Compass.batch_ok hw ht hn
  simpa only [batch,board_eq,Compass.batch] using h

end Rays

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
