import N18.Radial.ChartLatitudeExpress
import N18.Radial.ChartLatitudeSolveProof

namespace N18.Radial.Fast.Refine.Latitude.Express

variable {r : Fin 13 → ℕ} {c n : ℕ}

def allocation (p : Allocation n) : Charge n :=
  ⟨p.item.w,⟨p.level,p.level,p.item.w.weight⟩,p.item.m*p.item.w.weight⟩

def forget (S : Summary n) : Book n :=
  ⟨S.cash,S.allocations.map allocation⟩

theorem fee_eq (v : PriceRows.Table n) (p : Allocation n) :
    fee v p = PriceRows.cost v (allocation p) := by
  rcases p with ⟨⟨w,m,a,b,ha,hb⟩,k⟩
  subst a b
  by_cases h : w.weight = 0 <;>
    simp [fee,PriceRows.cost,allocation,PriceRows.numerator,h,sub_mul]

theorem forget_issue (v : PriceRows.Table (n+1)) (S : Summary (n+1)) (e : Asset) :
    forget (issue v S e) = Posting.post v (forget S) e.w e.m := by
  rcases e with ⟨w,m,a,b,ha,hb⟩
  subst a b
  rfl

def rebuild (pay : ByRule.Rule n) (B : Book 1) :=
  (inventory B).foldl (fun C e => pay C e.w e.m) (Book.empty n)

theorem fold_pack (l : List (Charge 1)) (xs : List Asset) :
    l.foldl (fun ys e => pack e :: ys) xs =
      l.foldl (fun ys e => pack e :: ys) [] ++ xs := by
  induction l generalizing xs with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (pack a :: xs),ih [pack a],List.append_assoc]
    rfl

theorem rebuild_one (pay : ByRule.Rule n) (B : Book 1) (w : Weights) (m : Int) :
    rebuild pay (gather B w m) = pay (rebuild pay B) w m := by
  simp only [gather,rebuild,inventory,List.foldl_cons]
  rw [fold_pack,List.foldl_append]
  rfl

theorem rebuild_pick (pay : ByRule.Rule n) (w : Two Int) (d : Floor) (q : Quad)
    (B : Book 1) :
    rebuild pay (Posting.pick gather w d q B) =
      Posting.pick pay w d q (rebuild pay B) := by
  simp only [Posting.pick, send, rebuild_one]

theorem rebuild_cover (pay : ByRule.Rule n) (depth : ℕ) (W : Spacing) (w : Two Int)
    (d : Floor) (q : Quad) (B : Book 1) :
    rebuild pay (Posting.cover gather depth W w d q B) =
      Posting.cover pay depth W w d q (rebuild pay B) := by
  induction depth generalizing W w d q B with
  | zero => exact rebuild_pick pay w d q B
  | succ depth ih =>
    rw [Posting.cover,Posting.cover]
    cases q.cut false <;> simp only [rebuild_pick,ih]

theorem rebuild_collect (pay : ByRule.Rule n) (Z : Test r c) (H : Cache 13 Word) :
    rebuild pay (Posting.collect Z H gather) = Posting.collect Z H pay := by
  unfold Posting.collect
  change _ = Fin.foldl 13 _ (rebuild pay (Book.empty 1))
  apply fold_through
  intro D i
  apply fold_through
  intro C j
  apply fold_through
  intro B k
  simp only [allFour,rebuild_cover]

theorem forget_fold (v : PriceRows.Table (n+1)) (xs : List Asset) (S : Summary (n+1)) :
    forget (xs.foldl (issue v) S) =
      xs.foldl (fun C e => Posting.post v C e.w e.m) (forget S) := by
  induction xs generalizing S with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons,ih,forget_issue]

theorem settle_eq (xs : List Asset) (v : Sheet (n+1)) (R : Reserve) (M : Market) :
    settle xs v R M =
      score (forget (xs.foldl (issue (PriceRows.table v)) ⟨Sheet.zero _,[]⟩)) R M := by
  simp only [settle,score,PriceRows.debit,Book.prices,Book.balance,forget,
    List.foldl_map,fee_eq]

theorem clearing_ok (Z : Test r c) (H : Cache 13 Word) (v : Sheet (n+1))
    (R : Reserve) (M : Market) :
    settle (inventory (Posting.collect Z H gather)) v R M =
      score (Basal.collect Z H (post (PriceRows.table v))) R M := by
  rw [settle_eq,forget_fold]
  change score (rebuild (Posting.post (PriceRows.table v)) (Posting.collect Z H gather)) R M = _
  rw [rebuild_collect,Posting.collect_eq,Posting.post_eq]

theorem passed {D : Board (fun i => r i+1) (c+1)} {dy : Cache 13 Word}
    {X : Signed (fun i => r i+1) (c+1)} {H : Cache 13 Word} {depth fuel : Nat}
    {R : Reserve} {M : Market} (h : run (r:=r) (c:=c) D dy X H depth fuel R M = true) :
    ∃ n : Nat, ∃ v : Sheet (n+1),
      runs (r:=r) (c:=c) D dy X H depth v R M = true := by
  simp only [run,clearing_ok] at h
  exact ⟨_,_,h⟩

end N18.Radial.Fast.Refine.Latitude.Express
