import N18.Radial.ChartFastPoolProof

namespace N18.Radial.Fast

open N18.Interpolation.LabelLaw.Ball.Chart


variable {n : ℕ}

def Sheet.see (v : Sheet n) : Batch.Ledger n := ⟨v.data,v.size⟩
def encodeSheet (v : Batch.Ledger n) : Sheet n := ⟨v.data,v.size⟩

def Piece.see (p : Piece n) : Pay.Share (Fin n) := ⟨p.lo,p.hi,p.amount⟩

def Weights.atom (w : Weights) (v : ℤ) : Batch.Atom :=
  ⟨w.first,w.second,w.low,w.high,w.weight,w.nominal.interval,v⟩

@[simp] theorem see_encode (v : Batch.Ledger n) : (encodeSheet v).see = v := rfl
@[simp] theorem encode_see (v : Sheet n) : encodeSheet v.see = v := rfl

namespace Sheet
variable (B : Sheet n) (k : Fin n) (w : Weights)

theorem key_ok : B.atKey k = B.see.atKey k := rfl

theorem scatter_ok (i : Fin 22) (f : Slot → ℤ) (ts : List Slot) :
    (B.scatter k i f ts).see = B.see.scatter k i f ts := by
  induction ts generalizing B with
  | nil => rfl
  | cons t l ih => exact ih (B.insert k (i,t) (f t))

theorem deposit_ok (m v : ℤ) :
    (B.deposit k w m).see = B.see.deposit k (w.atom v) m := by
  rw [deposit,Batch.Ledger.deposit]
  split
  · rfl
  · simp only [scatter_ok]
    rfl

theorem update_ok (s : Piece n) (v : ℤ) :
    (B.update w s).see = B.see.update (w.atom v) s.see := by
  rw [update,deposit_ok _ _ _ _ v,deposit_ok _ _ _ _ v]
  rfl

end Sheet

namespace Weights
variable (w : Weights) (m : ℤ)

theorem dot_ok (f : Axis → ℤ) : w.dot f = (w.atom m).dot f := rfl

theorem price_ok (v : Sheet n) :
    w.price v = fun k => (w.atom m).dot (v.see.atKey k) := rfl

theorem numerator_ok (s : Piece n) (v : Sheet n) :
    w.numerator s v = (w.atom m).numerator s.see v.see.atKey := rfl

end Weights
end N18.Radial.Fast
