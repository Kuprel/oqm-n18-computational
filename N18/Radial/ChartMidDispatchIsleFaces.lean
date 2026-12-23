import N18.Radial.ChartMidDispatchIsle
import N18.Radial.ChartMidDispatchSpurBluff

namespace N18.Radial.Fast.Refine.Latitude.Isle

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open Till (Panel Corner row square put)
open LocalSplit (view site)

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem get_row (T : Depot.Roots r c) (X : Signed (fun i => r i+1) (c+1)) (i : Fin 13)
    (j : Fin (r i+1)) (k : Fin (c+1)) (g : Pair) :
    at4 (((row T X i).get j).get k) g =
      put (at4 (((T.get i).get j).get k) g) (at4 (((X.get i).get j).get k) g) := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b <;> simp only [row,cache_ok,at4,Two.get,Bool.false_eq_true,↓reduceIte]

theorem get_chord (X Y : Signed r c) (i : Fin 13) (j : Fin (r i)) (l : Fin c) (g : Pair)
    (k m : ℕ) :
    at4 ((((Turn.chord k m X Y).get i).get j).get l) g =
      let a := at4 (((X.get i).get j).get l) g
      let b := at4 (((Y.get i).get j).get l) g
      Two.mk (Turn.segment k m a.t b.t) (Turn.segment k m a.f b.f) := by
  simp only [Turn.chord,keep_ok,cache_ok,save4_ok]

theorem sampled (X Y : Signed (fun i => r i+1) (c+1)) (T : Depot.Roots r c)
    (i : Fin 13) (j : Fin (r i)) (l : Fin c) (g : Pair) (k m : ℕ) :
    pick k m (square i (row T X i) j l g) (square i (row T Y i) j l g) =
      square i (row T (Turn.chord k m X Y) i) j l g := by
  simp only [square,get_row,get_chord]
  split <;> rfl

theorem entire (x y : ℤ) : Turn.segment 0 1 x y = min x y := by
  by_cases h : x ≤ y
  · simp [Turn.segment,h]
  · simp [Turn.segment,h,min_eq_right (le_of_not_ge h)]

theorem wide (x y : Till.Panel) : Border.shared x y = pick 0 1 x y := by
  simp only [pick,sample,entire,Border.shared,Border.low]

end N18.Radial.Fast.Refine.Latitude.Isle
