import N18.Radial.ChartFirstLeafCache
import N18.Radial.ChartFirstPostingProof
import N18.Radial.ChartFirstBoltProof

namespace N18.Radial.Fast.Refine.Latitude.Posting

open ShortProduct

variable {r : Fin 13 → ℕ} {c n : ℕ}

theorem weight_eq (W : Spacing) : weight W = W.weight := by
  funext s
  simp only [weight,Spacing.weight,side,Spacing.side,Word.subB_eq,Word.sumB_eq,
      Bolt.mul_eq,ShortProduct.mul_eq]

theorem keep_nn (q : Quad) (u v b : Bool) :
    0 ≤ (if q.keep b then (q.corner u v).signed.get b else 0) := by
  split
  · next h =>
    have g := of_decide_eq_true h
    simp only [Scores.minimum,Quad.scores,le_min_iff] at g
    cases u <;> cases v
    · exact g.1.1
    · exact g.1.2
    · exact g.2.1
    · exact g.2.2
  · exact le_rfl

theorem no_swap (q : Quad) (d : Floor) (hd : d.f = 0 ∧ d.t = 0) :
    q.swap d = false := by
  have h (u v : Bool) :
      decide ((q.corner u v).charge q.keep < d.get u - (q.corner u v).fee) = false := by
    apply decide_eq_false
    apply not_lt.mpr
    rw [Spot.charge]
    have e : d.get u = 0 := by cases u <;> first | exact hd.1 | exact hd.2
    rw [e]
    exact sub_le_sub (add_nonneg (keep_nn q u v false) (keep_nn q u v true)) le_rfl
  simp only [Quad.swap,h,Bool.or_self]

theorem swap_eq (d : Floor) (q : Quad) :
    (if d.f = 0 ∧ d.t = 0 then false else floorWins d q (save2 q.keep)) = q.swap d := by
  split
  · next e => exact (no_swap q d e).symm
  · have k : (save2 q.keep).get = q.keep := save2_ok _
    simp only [floorWins,k,Quad.swap]

theorem pick_eq (pay : ByRule.Rule n) (W : Spacing) (d : Floor) (q : Quad) (B : Book n) :
    pick pay (save2 (weight W)) d q B = Latitude.pick pay W d q B := by
  have k : (save2 q.keep).get = q.keep := save2_ok _
  simp only [pick,swap_eq,k,weight_eq,Latitude.pick,pricePost,floorPost]
  cases q.swap d <;> rfl

theorem cover_eq (pay : ByRule.Rule n) (depth : ℕ) (W : Spacing) (d : Floor) (q : Quad) (B : Book n) :
    cover pay depth W (save2 (weight W)) d q B =
      Latitude.Eager.cover pay depth W d q B := by
  induction depth generalizing W d q B with
  | zero => exact pick_eq pay W d q B
  | succ depth ih =>
    rw [cover,Latitude.Eager.cover]
    cases q.cut false <;> simp only [pick_eq,ih]

theorem collect_eq (Z : Test r c) (H : Cache 13 Word) (pay : ByRule.Rule n) :
    collect Z H pay = Basal.collect Z H pay := by
  simp only [collect,Basal.collect,walk,Basal.step,cover_eq,ground,Bolt.mul_eq,ShortProduct.mul_eq]
  rfl

theorem test_eq (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth : ℕ)
    (v : Sheet (n+1)) (R : Reserve) (M : Market) :
    test (r:=r) (c:=c) D dy X H depth v R M = Latitude.runs (r:=r) (c:=c) D dy X H depth v R M := by
  simp only [test,Latitude.runs,collect_eq,post_eq]

end N18.Radial.Fast.Refine.Latitude.Posting
