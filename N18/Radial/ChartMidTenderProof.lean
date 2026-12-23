import N18.Radial.ChartMidTender
import N18.Radial.ChartMidFundsProof

namespace N18.Radial.Fast.Refine.Latitude.Tender

open Express
variable {n : ℕ}

theorem value_eq : value (n:=n) = PriceRows.quote := rfl

theorem locate_eq (P : PriceRows.Table n) (w : Weights) (a b : PriceRows.Block) (m : ℤ)
    (fuel : ℕ) (i j : Fin n) :
    locate P w a b m fuel i j = (search (PriceRows.quote P w a b) m fuel i j).1 := by
  induction fuel generalizing i j with
  | zero => rfl
  | succ fuel ih =>
    rw [locate,search,value_eq]
    split
    · rfl
    · dsimp only
      split <;> apply ih

theorem tier_eq (P : PriceRows.Table (n+1)) (e : Asset) :
    tier P e = Posting.tier P e.w e.a e.b e.m := by
  simp only [tier,Posting.tier,locate_eq,value_eq]

theorem issue_eq : issue (n:=n) = Chunks.issue := by
  funext P S e
  simp only [issue,Chunks.issue,tier_eq]

theorem credit_eq : credit (n:=n) = Chunks.credit := by
  funext xs v
  simp only [credit,Chunks.credit,issue_eq]

theorem release_eq : release = Chunks.release := rfl

theorem paid_amount (w m z : ℤ) :
    (if w = 0 then true else if 0 < w then decide (z ≤ m) else decide (m ≤ z)) = true ↔
      (if w = 0 then 0 else max 0 ((z-m)*w)) = 0 := by
  split
  · simp
  · rename_i h
    rw [max_eq_left_iff]
    split
    · rename_i hp
      rw [decide_eq_true_eq]
      constructor
      · exact fun hv => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hp.le
      · intro hq
        by_contra! hv
        exact hq.not_gt (mul_pos (sub_pos.mpr hv) hp)
    · rename_i hn
      have neg : w < 0 := by omega
      rw [decide_eq_true_eq]
      constructor
      · exact fun hv => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) neg.le
      · intro hq
        by_contra! hv
        exact hq.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr hv) neg)

theorem paid_iff (v : PriceRows.Table n) (p : Allocation n) :
    paid v p = true ↔ fee v p = 0 :=
  paid_amount p.item.w.weight p.item.m (PriceRows.quote v p.item.w p.item.a p.item.b p.level)

theorem check_all (v : PriceRows.Table n) (xs : List (Allocation n)) (a : ℤ) (ha : 0 ≤ a) :
    xs.all (paid v) = true ∧ a = 0 ↔
      xs.foldl (fun m e => m + fee v e) a = 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have h : 0 ≤ fee v x := by
      dsimp only [fee]
      split
      · exact le_rfl
      · exact le_max_left _ _
    rw [List.foldl_cons,← ih _ (add_nonneg ha h),List.all_cons,Bool.and_eq_true,paid_iff]
    constructor
    · rintro ⟨⟨he,hxs⟩,ha'⟩
      exact ⟨hxs,by omega⟩
    · rintro ⟨hxs,hs⟩
      exact ⟨⟨by omega,hxs⟩,by omega⟩

theorem check_eq (xs : List (Allocation n)) (v : PriceRows.Table n) :
    check xs v = decide (xs.foldl (fun m e => m + fee v e) 0 = 0) := by
  rw [Bool.eq_iff_iff,check,decide_eq_true_eq,← check_all v xs 0 le_rfl]
  simp

end N18.Radial.Fast.Refine.Latitude.Tender
