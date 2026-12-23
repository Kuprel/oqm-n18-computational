import N18.Radial.ChartMidQuilt
import N18.Radial.ChartSpacing

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Chart.Lattice
open N18.Radial.Fast (at4 save4 cache keep)

namespace Quilt

structure ChartBox where
  okay : Bool
  panes : Fast.Four Packet

def prepare (U : Focus) (n : ℕ) (i : Fin 13) (E : Edges) : ChartBox :=
  let D := refineGrid U i n E
  let h := E.fits 16 && decide (∀ s : Fast.Pair, inRange E.areaI (at4 D s).matrix)
  ⟨h,save4 fun s => (layer i s).packet E (at4 D s)⟩

variable (G : Layout)

abbrev Boxes := Fast.Family (fun i : Fin 13 => Fast.Cache (G.rows i) (Fast.Cache G.cols ChartBox))

def sheet (w : Site) (n : ℕ) : Boxes G :=
  let U := focus w
  keep fun i => cache fun j => cache fun k => prepare U n i (edges G i j k)

variable {G}

def cell (X : Boxes G) (i : Fin 13) (j : Fin (G.rows i)) (k : Fin G.cols) :=
  ((X.get i).get j).get k

def ready (X : Boxes G) := decide (∀ i j k, (cell X i j k).okay)

theorem evaluated {w : Site} (hw : w.Valid) (ht : w.Tables)
    {n : ℕ} (hn : n ≤ 5) (r : ready (sheet G w n))
    (i : Fin 13) (j : Fin (G.rows i)) (k : Fin G.cols) (s : Fast.Pair)
    {t : ℕ} (dual : Bool) (B : Block 88 (t+1)) (f : Bool) {d : ℤ} (hd : 0 < d) :
    Prices w (points dual (shellReal B)) s.1 s.2 (tile G i j k).region
      ((Book.decode ((at4 (cell (sheet G w n) i j k).panes s).price
        ((layer i s).terms dual B) f d)).compose (layer i s).select) := by
  have q := of_decide_eq_true r i j k
  simp only [cell,sheet,Fast.keep_ok,Fast.cache_ok,prepare,Bool.and_eq_true,
    decide_eq_true_eq] at q
  simp only [cell,sheet,Fast.keep_ok,Fast.cache_ok,prepare,Fast.save4_ok]
  exact (known_grid hw ht i s (good G i j k) (aligned G i j k) q.1 hn (q.2 s)).batch
    (good G i j k) ((aligned G i j k).mono (by norm_num)) (inside G i j k s) hw dual B f hd

end Quilt

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
