import N18.Radial.ChartFastDiscount

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable (Q : Batch.Quote) (w : Weights) (m : ℤ) (s : Piece (Q.levels+1))

theorem interpret_part {n : ℕ} (P : Bid n) :
    (P.part w m).see =
    Batch.choose (fun k => (w.atom m).dot (P.prior.see.atKey k))
      (m-P.pay w) w.weight := by
  rw [Bid.part,choose_ok,Weights.price_ok _ m]

theorem part_ok : ((fromQuote Q).part w m).see = Q.part (w.atom m) := by
  have e : (fromQuote Q).prior.see = Q.prior := rfl
  rw [interpret_part,e,pay_ok]
  rfl

theorem charged_ok :
    (fromQuote Q).cost (encodeSheet Q.prices) w m s =
      if Q.upper then (w.atom m).spend s.see Q.prices.atKey Q.G else 0 := by
  have h : (fromQuote Q).upper = Q.upper := rfl
  rw [Bid.cost,pay_ok,h,Weights.numerator_ok _ m,see_encode]
  rfl

theorem error_ok :
    (fromQuote Q).error (encodeSheet Q.prices) w m s =
      if Q.test (w.atom m) s.see then 0 else 1 := by
  have u : (fromQuote Q).upper = Q.upper := rfl
  rw [Bid.error,Batch.Quote.test,u,Weights.numerator_ok _ m,see_encode]
  cases Q.upper <;> simp only [if_true,Bool.false_eq_true,if_false,decide_eq_true_eq]
  all_goals rfl

def Realizes (z : Site) (w : Weights) :=
  z.w = w ∧ z.spare = (w.atom 0).spill ∧ z.zero = (w.atom 0).equator

theorem realize_site :
    Realizes (makeSite w Pay.dWord Pay.zWord) w := ⟨rfl,rfl,rfl⟩

theorem step_ok (B : Totals (Q.levels+1)) (z : Site) (h : Realizes z w) :
    ((fromQuote Q).step (encodeSheet Q.prices) B z m).see =
    Q.add B.see (w.atom m) := by
  simp only [Bid.step, Totals.see, h.1,h.2.1,h.2.2,
    Sheet.update_ok _ _ _ m,charged_ok,error_ok,part_ok]
  rfl

end N18.Radial.Fast
