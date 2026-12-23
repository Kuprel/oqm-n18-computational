import N18.Radial.ChartFastChooseProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart

variable (Q : Batch.Quote) (w : Weights) (m : ℤ) (s : Piece (Q.levels+1))

theorem pay_general {n : ℕ} (P : Bid n) :
    P.pay w = (P.rebate.interval.mul w.nominal.interval).b := by
  rw [Bid.pay, Word.b_ok,Word.prod_ok]

theorem rebate_ok : (fromQuote Q).rebate.interval = Q.G := by
  simp only [fromQuote,Word.encode_ok]

theorem pay_ok : (fromQuote Q).pay w = (Q.G.mul w.nominal.interval).b := by
  rw [pay_general,rebate_ok]

end N18.Radial.Fast
