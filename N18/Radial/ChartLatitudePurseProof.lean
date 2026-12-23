import N18.Radial.ChartLatitudePurse
import N18.Radial.ChartMidBarterProof

namespace N18.Radial.Fast.Refine.Latitude.Purse

open Till (Note Bids Offer)

theorem propose_eq (M : Market) (z D A : Sheet 1) (xs : Bids) (k last : Nat) (B : Sheet 1) :
    propose (Barter.prepare M) z D A xs k last B = Till.propose M z D A xs k last B := by
  induction k generalizing last B with
  | zero => rfl
  | succ k ih =>
    rw [propose,Till.propose]
    simp only [Barter.charge_eq,ih]

theorem next_eq (M : Market) (z D : Sheet 1) (xs : Bids) :
    next (Barter.prepare M) z D xs = Till.next M z D xs := by
  simp only [next,Till.next,Barter.charge_eq,propose_eq]

theorem rounds_eq (M : Market) (z : Sheet 1) (fuel : Nat) (D : Sheet 1) (xs : Bids) (vs : List (Sheet 1)) :
    rounds (Barter.prepare M) z fuel D xs vs = Till.rounds M z fuel D xs vs := by
  induction fuel generalizing D xs vs with
  | zero => simp only [rounds,Till.rounds,Barter.charge_eq]
  | succ fuel ih =>
    rw [rounds,Till.rounds]
    simp only [Barter.charge_eq,next_eq,ih]

theorem pay_eq (xs : Array Note) (R : Reserve) (M : Market) (fuel : Nat) :
    pay xs R M fuel = Vault.settle xs (Solve.flatten (Vault.guides xs R M fuel)) R M := by
  have hg : guides (Barter.prepare M) xs R M fuel = Vault.guides xs R M fuel := by
    simp only [guides,Vault.guides,rounds_eq]
  unfold pay
  dsimp only
  rw [hg]
  simp only [settle,Vault.settle,Barter.actual_eq]

theorem run_eq {r : Fin 13 → ℕ} {c : ℕ} :
    run (r:=r) (c:=c) = Forest.run := by
  funext T F D dy X H depth fuel R M
  simp only [run,pay_eq,Forest.run]

end N18.Radial.Fast.Refine.Latitude.Purse
