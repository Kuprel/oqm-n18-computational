import N18.Radial.ChartMidDispatchRule

namespace N18.Radial.Fast.Refine.Latitude.Dispatch

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {n : ℕ}

def accepted (V : Sheet n) (zs : List (Mark n)) :=
  ∀ t ∈ zs, Till.paid (PriceRows.table V) t = true

def Clean (V : Sheet n) (xs : List (Charge n)) :=
  ∀ t ∈ xs, PriceRows.cost (PriceRows.table V) t = 0

theorem paid_cost (V : Sheet n) (e : Mark n)
    (h : Till.paid (PriceRows.table V) e = true) :
    PriceRows.cost (PriceRows.table V) (Express.allocation ⟨asset e.1,e.2⟩) = 0 := by
  rw [Till.paid_eq,Counter.paid_eq,Bracket.paid_eq,Tender.paid_iff,Express.fee_eq] at h
  exact h

theorem clean_fold (V : Sheet n) (xs : List (Mark n)) (B : Book n)
    (h : accepted V xs) (q : Clean V B.entries) :
    Clean V (xs.foldl write B).entries := by
  induction xs generalizing B with
  | nil => exact q
  | cons e xs ih =>
    apply ih (write B e) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    intro y hy
    rcases List.mem_cons.mp hy with u|u
    · subst y
      exact paid_cost V e (h e List.mem_cons_self)
    · exact q y u

theorem clean_zero (V : Sheet n) (xs : List (Charge n)) (h : Clean V xs) :
    xs.foldl (fun z x => z + PriceRows.cost (PriceRows.table V) x) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [List.foldl_cons,h e List.mem_cons_self,add_zero]
    exact ih fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem debit_zero (V : Sheet n) (zs : List (Mark n)) (h : accepted V zs) :
    PriceRows.debit (record zs) V = 0 := by
  have q : Clean V (Book.empty n).entries := by
    intro x hx
    cases hx
  exact clean_zero V _ (clean_fold V zs _ h q)

theorem score_of_accepted (V : Sheet n) (zs : List (Mark n)) (R : Reserve) (M : Market)
    (h : accepted V zs) (p : V.passes V = true) (e : (record zs).prices R M 13500 = V) :
    score (record zs) R M = true := by
  simp only [score,e,p,debit_zero V zs h,decide_true,Bool.and_self]

theorem record_prices (vs : Array Level) (h : ∀ v ∈ vs.toList, Valid v)
    (zs : List (Mark vs.size)) (q : (marks vs).Perm zs) (R : Reserve) (M : Market) :
    (record zs).prices R M 13500 = prices (Barter.prepare M) R M vs := by
  simp only [Book.prices,Book.balance,table_eq vs h zs q,prices,Barter.actual_eq]

theorem settle_score (vs : Array Level) (h : ∀ v ∈ vs.toList, Valid v)
    (zs : List (Mark vs.size)) (q : (marks vs).Perm zs) (R : Reserve) (M : Market)
    (s : settle (Barter.prepare M) R M vs = true) :
    score (record zs) R M = true := by
  obtain ⟨p,r⟩ := Bool.and_eq_true_iff.mp s
  apply score_of_accepted _ _ R M _ p (record_prices vs h zs q R M)
  exact fun t ht => paid_marks vs _ r t (q.mem_iff.mpr ht)

end N18.Radial.Fast.Refine.Latitude.Dispatch
