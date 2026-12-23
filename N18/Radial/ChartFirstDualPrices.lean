import N18.Radial.ChartFirstDualQuote

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Ranked Finset Pay Fixed Bank Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Dual

variable {n : ℕ} (L : Layout) (B : Book n) (A : ArrayK) (q : ℕ)

def funds := quantize q + Pay.extra L

def prices :=
  Cap.prices B (allowance (Fast.board L)) (Fast.formMarket A) weights q

def asked (b : Bool) (k : Fin n) (i : Axis) :=
  Cap.quote denWord (A i) (cumulative B.table.atKey b k) (funds L q)

def multiplier (b : Bool) (k : Fin n) (i : Axis) :=
  real (Cap.dual denWord (A i) (cumulative B.table.atKey b k) (funds L q))

theorem prices_eq (k : Fin n) (i : Axis) :
    (prices L B A q).atKey k i = up (asked L B A q true k i + asked L B A q false k i) 2 := by
  have eq (b : Bool) :
      (B.table.accumulate b).atKey k = cumulative B.table.atKey b k := by
    rw [Fast.Sheet.key_ok,Fast.Sheet.accumulate_ok,Batch.accumulate_eq]
    rfl
  simp only [prices,Cap.prices,Fast.Sheet.atKey_ok,weights_ok,Fast.market_key,
    Batch.cacheMatrix_eq,eq,spare_eq,asked,funds]
  rfl

theorem estimate_ok (b : Bool) (k : Fin n) (i : Axis) :
    bound (charges A) (multiplier L B A q b k i) (mass (funds L q))
      (Factors.running (ledger B) b k) i ≤ real (asked L B A q b k i) := by
  have e : Factors.running (ledger B) b k =
      fun i => mass (cumulative B.table.atKey b k i) := funext (cumulative_ok _ b k)
  rw [e]
  exact quote_ok _ _ _ _

theorem prices_ok (k : Fin n) (i : Axis) :
    (bound (charges A) (multiplier L B A q true k i) (mass (funds L q))
      (Factors.running (ledger B) true k) i +
     bound (charges A) (multiplier L B A q false k i) (mass (funds L q))
      (Factors.running (ledger B) false k) i) / 2 ≤ values (prices L B A q) k i := by
  rw [values,prices_eq]
  exact Pay.average (estimate_ok L B A q true k i) (estimate_ok L B A q false k i)

theorem prices_nn {V : Fast.Sheet n} (h : V.passes V = true) (k : Fin n) (i : Axis) :
    0 ≤ values V k i := by
  have f : (List.finRange n).all (fun l => axes.all (fun j =>
      decide (0 ≤ V.atKey l j ∧ V.atKey l j ≤ V.atKey l j))) = true := h
  have e := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp f k (by simp)) i (axes_mem i))
  exact real_zero.ge.trans (real_le e.1)

end Dual

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
