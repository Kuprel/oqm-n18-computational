import N18.Radial.ChartMidVault
import N18.Radial.ChartMidSignalProof

namespace N18.Radial.Fast.Refine.Latitude.Vault

open Till (Note Panel)
open Chunks (Ledger)

def listed (xs : Array Note) := xs.toList.reverse

theorem pick_eq (w : Two ℤ) (d : Floor) (q : Panel) (a b : Bool) (xs : Array Note) :
    listed (pick w d q a b xs) = Signal.pick w d q a b (listed xs) := by
  simp only [listed,pick,Signal.pick,Array.toList_push,List.reverse_append,List.reverse_singleton,
    List.singleton_append]

theorem cover_eq (n : ℕ) (t : Terrace.Tree) (a : Bool) (q : Panel) (xs : Array Note) :
    listed (cover n t a q xs) = Signal.cover n t a q (listed xs) := by
  induction n generalizing t q xs with
  | zero => cases t <;> exact pick_eq _ _ _ _ _ _
  | succ n ih =>
    cases t with
    | leaf => exact pick_eq _ _ _ _ _ _
    | fork =>
      rw [cover,Signal.cover]
      cases Signal.axis q (Signal.neg q false) (Signal.neg q true) <;>
        simp only [pick_eq,ih]

variable {r : Fin 13 → ℕ} {c n : ℕ}

theorem collect_eq (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word) :
    listed (collect T Z H) = Signal.collect T Z H := by
  unfold collect Signal.collect
  change _ = Fin.foldl 13 _ (listed #[])
  apply fold_through
  intro B i
  apply fold_through
  intro C j
  apply fold_through
  intro D k
  simp only [allFour,cover_eq]

theorem guides_eq (xs : Array Note) (R : Reserve) (M : Market) (fuel : ℕ) :
    guides xs R M fuel = Till.guides xs.toList R M fuel := by
  simp only [guides,Till.guides,Array.foldl_toList]

def book (v : Bills n) : Till.Bills n := (v.1,v.2.toList.reverse)

theorem issued (P : PriceRows.Table (n+1)) (xs : Array Note) :
    book (xs.foldl (issue P) (Ledger.zero _,#[])) =
      xs.toList.foldl (Till.issue P) (Ledger.zero _,[]) := by
  have h (t : Bills (n+1)) (e : Note) : book (issue P t e) = Till.issue P (book t) e := by
    simp [book,issue,Till.issue]
  rw [← Array.foldl_toList,Chunks.commuting _ _ _ h]
  rfl

theorem settle_eq (xs : Array Note) (V : Sheet (n+1)) (R : Reserve) (M : Market) :
    settle xs V R M = Till.settle xs.toList V R M := by
  simp only [settle,Till.settle,← issued,book,List.all_reverse,Array.all_toList]

theorem run_eq (D : Board (fun i => r i+1) (c+1)) :
    run (Depot.board (r:=r) (c:=c) D) D = Joint.run (r:=r) (c:=c) D := by
  rw [← Signal.run_eq]
  funext dy X H depth fuel R M
  unfold run Signal.run
  dsimp only
  rw [guides_eq,settle_eq,← collect_eq,listed,List.reverse_reverse]

end N18.Radial.Fast.Refine.Latitude.Vault
