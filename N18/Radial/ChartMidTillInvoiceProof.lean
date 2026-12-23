import N18.Radial.ChartMidTillInvoice
import N18.Radial.ChartMidTillCartProof

namespace N18.Radial.Fast.Refine.Latitude.Till

variable {n : ℕ}

theorem locate_eq (P : PriceRows.Table n) (e : Note) (fuel : ℕ) (i j : Fin n) :
    locate P e fuel i j = Counter.locate P e.view fuel i j := by
  induction fuel generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [locate,Counter.locate]
    simp only [less_eq,ih]

theorem tier_eq (P : PriceRows.Table (n+1)) (e : Note) :
    tier P e = Counter.tier P e.view := by
  simp only [tier,Counter.tier,less_eq,locate_eq]
  rfl

def item (p : Note × Fin n) := (p.1.view,p.2)

def book (s : Bills n) : Counter.Bills n := (s.1,s.2.map item)

theorem paid_eq (P : PriceRows.Table n) (p : Note × Fin n) :
    paid P p = Counter.paid P (item p) := by
  simp only [paid,Counter.paid,item,less_eq]
  rfl

theorem issued (P : PriceRows.Table (n+1)) (xs : List Note) :
    book (xs.foldl (issue P) (Chunks.Ledger.zero _,[])) =
      (decode xs).foldl (Counter.issue P) (Chunks.Ledger.zero _,[]) := by
  let f := fun S (e : Note) => Counter.issue P S e.view
  have h (t : Bills (n+1)) (e : Note) : book (issue P t e) = f (book t) e := by
    simp only [book,issue,f,Counter.issue,List.map_cons,tier_eq,deposit_eq,item]
  rw [Chunks.commuting _ _ f h]
  simp [f,book,decode,List.foldl_map]

theorem settle_eq (xs : List Note) (V : Sheet (n+1)) (R : Reserve) (M : Market) :
    settle xs V R M = Counter.settle (decode xs) V R M := by
  simp only [settle,Counter.settle,← issued,book,List.all_map,Function.comp_def,← paid_eq]

end N18.Radial.Fast.Refine.Latitude.Till
