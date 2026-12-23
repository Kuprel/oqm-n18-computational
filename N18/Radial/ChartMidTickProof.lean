import N18.Radial.ChartMidTickScale

namespace N18.Radial.TinyNative.Delta.Quick.Ticks

open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)

theorem upper_eq (w : Values) (e : Envelope) : upper (table w) w e = e.upper w := by
  simp only [upper]
  split
  · next h =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
    simp only [table,get_ofFn,top_eq,exactAt_eq a,exactAt_eq b,Envelope.upper]
  · rfl

theorem bid_eq (w : Values) (b : Block) : bid (table w) w b = b.bid w := by
  simp only [bid,upper_eq,Block.bid]

theorem offer_eq (bs : List Block) (w : Values) : offer bs w = bids bs w := by
  simp only [offer,bid_eq,bids]

theorem arrange_eq (bs : List Block) (w : Values) :
    arrange bs w =
      create fun i => (events (bids bs w) i).mergeSort fun l r => l.p ≤ r.p := by
  rw [arrange,offer_eq,sorted_eq]

theorem charges_eq (bs : List Block) (w : Values) :
    charges bs w = Delta.charges bs w := by
  simp only [charges,offer_eq,entries_eq,Delta.charges]

theorem refineWeights_eq (U : Cells) (bs : List Block) (n : Nat) (w : Values) :
    refineWeights U bs n w = Delta.refineWeights U bs n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [refineWeights,Delta.refineWeights,charges_eq,ih]

end N18.Radial.TinyNative.Delta.Quick.Ticks
