import N18.Radial.ChartMidDispatchSlope
import N18.Radial.ChartMidDispatchSkipSlice

namespace N18.Radial.Fast.Refine.Latitude.LocalSplit

open Till (Note Bids Panel line branch row square)
open N18.Interpolation.LabelLaw.Ball.Chart
open Signal (neg)
open Dispatch (applied)
open Streaming (sort)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def post (W : Spacing) (d : Floor) (q : Till.Panel) (xs : Bids) :=
  Glen.pick (save2 (Posting.weight W)) d q (!(neg q false)) (!(neg q true)) xs

def paths (z : ℤ) : ℕ → Spacing → Floor → Till.Panel → Bids → Bids
  | 0,W,d,q,xs => post W d q xs
  | n+1,W,d,q,xs =>
    match choose z q (neg q false) (neg q true) with
    | none => post W d q xs
    | some a =>
      let sub (b : Bool) := paths z n (W.branch a b) (d.branch a b)
        (branch q (line q a) a b)
      sub true (sub false xs)

theorem prepared (z : ℤ) (P : PriceRows.Table 1) (n m : ℕ) (h : n ≤ m)
    (W : Spacing) (d f : Floor) (q : Till.Panel) (xs : Bids) :
    sort P (paths z n W d q xs) =
      cover z P n (Terrace.prepare m W f) d q (sort P xs) := by
  induction n generalizing m W d f q xs with
  | zero =>
    cases m <;> simp only [paths,post,cover,Terrace.prepare,Streaming.pick_eq]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [paths,Terrace.prepare,cover]
      dsimp only
      cases choose z q (neg q false) (neg q true) with
      | none => exact Streaming.pick_eq _ _ _ _ _ _ _
      | some a =>
        cases a <;> simp only [Bool.false_eq_true,↓reduceIte,Thunk.get,Pith.line_eq,
          Forest.shift_eq,← ih m (by omega)]
        rfl

variable {r : Fin 13 → ℕ} {c : ℕ}

def details (z : ℤ) (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := row T Z.signed i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let d := Posting.ground H i W
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          paths z Z.depth W (Terrace.baseLine (g.1 && g.2) d)
            (square i A j k g) E) D) C) B) #[]

theorem details_ok (z : ℤ) (P : PriceRows.Table 1) (T : Depot.Roots r c)
    (Z : Test r c) (H : Cache 13 Word) (m : ℕ) (h : Z.depth ≤ m) :
    sort P (details z T Z H) = collect z P T
      (Forest.prepare (r:=r) (c:=c) Z.board Z.dy m) Z H := by
  unfold details collect
  change _ = Fin.foldl 13 _ (sort P #[])
  apply fold_through
  intro B i
  apply fold_through
  intro C j
  apply fold_through
  intro D k
  simp only [allFour,Forest.prepare,keep_ok,cache_ok,Forest.spacing_eq Z,← prepared z P _ m h]

end N18.Radial.Fast.Refine.Latitude.LocalSplit
