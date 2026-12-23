import N18.Radial.ChartFirstLimbBid
import N18.Radial.ChartFirstLimbProof

namespace N18.Radial.Fast.Limb

variable {n : ℕ}

theorem search_eq (cost : Fin n → ℤ) (m w : ℤ) (fuel : ℕ) (i j : Fin n) :
    search cost m w fuel i j (cost i) (cost j) =
      let p := Fast.search cost m fuel i j
      split p.1 p.2 (cost p.1) (cost p.2) m w := by
  induction fuel generalizing i j with
  | zero => rfl
  | succ f ih =>
    simp only [search,Fast.search]
    split
    · rfl
    · split <;> apply ih

def restore (cost : Fin n → ℤ) (s : Piece n) : Bracket n :=
  ⟨s,cost s.lo,cost s.hi⟩

theorem choose_eq (cost : Fin (n+1) → ℤ) (m w : ℤ) :
    choose cost m w = restore cost (Fast.choose cost m w) := by
  simp only [choose,Fast.choose,search_eq]
  split <;> rfl

theorem apply_eq (Q : Bid n) : Limb.apply Q = Q.applyTo := by
  funext D a m
  simp only [Limb.apply,Bid.applyTo,price_eq,choose_eq,restore,update_eq]

theorem certify_eq (Q : Bid n) (h : Q.upper = false) :
    certify Q = Q.step Q.prior := by
  funext D a m
  simp only [certify,Bid.step,Bid.cost,Bid.error,Bid.part,h,Bool.false_eq_true,if_false,
    price_eq,choose_eq,restore,update_eq,Weights.numerator,add_zero]
  rfl

theorem charge_eq (V : Sheet n) : charge V = Pending.process V := by
  funext p
  simp only [charge,Pending.process,numerator_eq]

theorem due_eq (D : Pending n) (V : Sheet n) : due D V = D.due V := by
  simp only [due,Pending.due,charge_eq]

variable {r : Fin 13 → ℕ} {k : ℕ} (Q : Bid n) (D : Board r k) (X : Field r k)

theorem upper_eq : upper Q D X = Q.collect D X := by
  rw [upper,apply_eq]
  rfl

theorem lower_eq (h : Q.upper = false) : lower Q D X = Q.tally Q.prior D X := by
  rw [lower,certify_eq _ h]
  rfl

end N18.Radial.Fast.Limb
