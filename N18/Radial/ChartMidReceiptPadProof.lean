import N18.Radial.ChartMidReceiptPad
import N18.Radial.ChartMidCartProof

namespace N18.Radial.Fast.Refine.Latitude.Counter

variable {n : ℕ}

theorem locate_eq (V : PriceRows.Table n) (e : Slip) (fuel : ℕ) (i j : Fin n) :
    locate V e fuel i j = Bracket.locate V (view e).w e.a e.b e.value fuel i j := by
  induction fuel generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [locate,Bracket.locate]
    simp only [less_eq,ih]

theorem tier_eq (V : PriceRows.Table (n+1)) (e : Slip) :
    tier V e = Bracket.tier V (view e) := by
  simp only [tier,Bracket.tier,less_eq,locate_eq,view]
  rfl

def item (p : Slip × Fin n) : Express.Allocation n := ⟨view p.1,p.2⟩

def book (s : Bills n) : Chunks.Bills n := (s.1,s.2.map item)

theorem paid_eq (V : PriceRows.Table n) (p : Slip × Fin n) :
    paid V p = Bracket.paid V (item p) := by
  simp only [paid,Bracket.paid,item,less_eq,view]
  rfl

theorem issued (V : PriceRows.Table (n+1)) (xs : List Slip) :
    book (xs.foldl (issue V) (Chunks.Ledger.zero _,[])) =
      (decode xs).foldl (Bracket.issue V) (Chunks.Ledger.zero _,[]) := by
  let f := fun S e => Bracket.issue V S (view e)
  have h (t : Bills (n+1)) (e : Slip) : book (issue V t e) = f (book t) e := by
    simp only [book,issue,f,Bracket.issue,List.map_cons,tier_eq,deposit_eq,item,view]
  rw [Chunks.commuting _ _ f h]
  simp [f,book,decode,List.foldl_map]

theorem settle_eq (xs : List Slip) (V : Sheet (n+1)) (R : Reserve) (M : Market) :
    settle xs V R M = Bracket.settle (decode xs) V R M := by
  simp only [settle,Bracket.settle,Bracket.credit,← issued,Chunks.Bills.view,
    book,Bracket.check,List.all_map,Function.comp_def,← paid_eq]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem restore (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word) :
    decode (collect T Z H).reverse = (Depot.collect T Z H).reverse := by
  rw [← collect_eq,decode,decode,List.map_reverse]

theorem run_eq (D : Board (fun i => r i+1) (c+1)) :
    run (Depot.board (r:=r) (c:=c) D) D = Joint.run (r:=r) (c:=c) D := by
  rw [← Depot.run_eq]
  funext dy X H depth fuel R M
  unfold run Depot.run
  dsimp only
  rw [guides_eq,settle_eq,restore]

end N18.Radial.Fast.Refine.Latitude.Counter
