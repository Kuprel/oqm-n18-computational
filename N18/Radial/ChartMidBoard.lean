import N18.Radial.ChartMidAxisTree

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open N18.Radial.Fast (at4 save4 cache keep)

namespace Shelf

def card (J : Guide) (U : Focus) (n : ℕ) (x y : AxisTree) : Quilt.ChartBox :=
  let E := ends x.root y.root
  let D := fold J U n x y
  let h := E.fits 16 && decide (∀ s : Fast.Pair, inRange E.areaI (at4 D s).matrix)
  let a := x.root.left
  let b := x.root.right
  let c := y.root.left
  let d := y.root.right
  ⟨h,save4 fun s => ⟨corners (at4 J s) a b c d,at4 D s,E.areaI,Edges.drift E.c E.d⟩⟩

theorem card_eq (J : Guide) (U : Focus) (i : Fin 13) (n : ℕ) (E : Edges) :
    card J U n (grow n E.a E.b) (grow n E.c E.d) = prepare J U n i E := by
  simp only [card,fold_eq J U i,grow_root]
  rfl

def board (G : Layout) (w : Site) (n : ℕ) : Quilt.Boxes G :=
  let U := focus w
  let C := labels
  let ys := cache fun k : Fin G.cols => grow n (Quilt.phi G k.val) (Quilt.phi G (k.val+1))
  keep fun i =>
    let J := guide C i
    cache fun j =>
      let x := grow n (Quilt.alpha G i j.val) (Quilt.alpha G i (j.val+1))
      cache fun k => card J U n x (ys.get k)

theorem board_eq (G : Layout) (w : Site) (n : ℕ) : board G w n = sheet G w n := by
  simp only [board,sheet,Fast.cache_ok]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  exact card_eq _ _ i n (Quilt.edges G i j k)

def check (w : Site) (n : ℕ) (G : Layout) {k m : ℕ} (η : ℚ) (a b : ℕ)
    (ps : List (Whole.Plan G k m)) :=
  let X := board G w n
  let g := geometry labels w
  !ps.isEmpty && Quilt.ready X && route g X η b a ps

theorem check_ok {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    {G : Layout} {k m : ℕ} {ps : List (Whole.Plan G k m)} {η : ℚ} {a b : ℕ}
    (h : check w n G η a b ps) : w.Check a b η := by
  simp only [check,board_eq] at h
  exact execute_ok hw ht hn h

end Shelf

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
