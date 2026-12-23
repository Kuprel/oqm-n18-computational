import N18.Radial.ChartMidDecodeScatter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Chart.Lattice

namespace Quilt

abbrev Marks (G : Layout) := (i : Fin 13) → Fin (G.rows i) → Fin G.cols → Fast.Pair → ℤ

variable {G : Layout} {t : ℕ}

def charge (P : Packet) (T : Terms) (m : ℤ) :=
  P.price T (decide (m < 0)) (max 1 (mag m))

def sectionCost (X : Boxes G) (m : Marks G) (dual : Bool) (B : Block 88 (t+1))
    (s : Fast.Pair) (i : Fin 13) :=
  let L := layer i s
  let T := L.terms dual B
  let U := Book.collect fun j =>
    Book.collect fun k => charge (Fast.at4 (cell X i j k).panes s) T (m i j k s)
  Ledger.scatter L.embed U

def due (X : Boxes G) (m : Marks G) (dual : Bool) (B : Block 88 (t+1))
    (s : Fast.Pair) := Book.collect (sectionCost X m dual B s)

variable {w : Site} (hw : w.Valid) (ht : w.Tables) {n : ℕ} (hn : n ≤ 5)
    (r : ready (sheet G w n)) (m : Marks G) (dual : Bool) (B : Block 88 (t+1))

include hw ht hn r in
theorem section_price (s : Fast.Pair) (i : Fin 13) :
    Prices w (points dual (shellReal B)) s.1 s.2 (⋃ j, ⋃ k, (tile G i j k).region)
      (Book.decode (sectionCost (sheet G w n) m dual B s i)) := by
  simp only [sectionCost,Book.scatter_eq]
  apply Prices.localSum hw _ (fun j => MeasurableSet.iUnion fun k => (tile G i j k).measurable)
  intro j
  apply Prices.localSum hw _ (fun k => (tile G i j k).measurable)
  intro k
  exact evaluated hw ht hn r i j k s dual B _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

include hw ht hn r in
theorem total_price (s : Fast.Pair) :
    Prices w (points dual (shellReal B)) s.1 s.2 Set.univ
      (Book.decode (due (sheet G w n) m dual B s)) := by
  have e : Prices w (points dual (shellReal B)) s.1 s.2 (panels G)
      (Book.decode (due (sheet G w n) m dual B s)) := by
    apply Prices.globalSum hw _ _ _ (section_price hw ht hn r m dual B s)
    exact fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun k => (tile G i j k).measurable
  exact e.weaken hw (cover G)

end Quilt

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
