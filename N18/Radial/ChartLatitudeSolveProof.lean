import N18.Radial.ChartLatitudeSolve
import N18.Radial.ChartFirstLeafCacheProof
import N18.Radial.ChartFastFieldProof

namespace N18.Radial.Fast.Refine.Latitude.Solve

variable {r : Fin 13 → Nat} {c n : Nat}

theorem rebuild_one (pay : ByRule.Rule n) (B : Book 1) (w : Weights) (m : Int) :
    rebuild pay (gather B w m) = pay (rebuild pay B) w m := by
  simp [gather, rebuild, List.foldl_append]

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

theorem verify_eq (Z : Test r c) (H : Cache 13 Word) (v : Sheet (n+1)) (R : Reserve)
    (M : Market) :
    verify (Posting.collect Z H gather) v R M =
      score (Basal.collect Z H (post (PriceRows.table v))) R M := by
  rw [verify,rebuild_collect,Posting.collect_eq,Posting.post_eq]

theorem passed {D : Board (fun i => r i+1) (c+1)} {dy : Cache 13 Word}
    {X : Signed (fun i => r i+1) (c+1)} {H : Cache 13 Word} {depth fuel : Nat}
    {R : Reserve} {M : Market} (h : run (r:=r) (c:=c) D dy X H depth fuel R M = true) :
    ∃ n : Nat, ∃ v : Sheet (n+1),
      runs (r:=r) (c:=c) D dy X H depth v R M = true := by
  simp only [run,verify_eq] at h
  exact ⟨_,_,h⟩

end N18.Radial.Fast.Refine.Latitude.Solve
