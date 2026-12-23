import N18.Radial.ChartBatchSum

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


namespace Count
variable {n : ℕ} (D : Count n) (A : ArrayK) (q : ℕ)

def levels (i : Axis) :=
  Pay.mixed (Fixed.rate A i) (quantize q + D.spare) (Fixed.base A i) D.zero

def actual :=
  let K := cacheMatrix A
  let z := cached (D.levels K q)
  let left := accumulate D.booked false
  let right := accumulate D.booked true
  Ledger.tabulate (n:=n) fun k i =>
    up (filterTotal K z (right.atKey k) i + filterTotal K z (left.atKey k) i) 2

def passes (V : Ledger n) :=
  let W := D.actual A q
  (List.finRange n).all fun k =>
    Fixed.axes.all fun a =>
      decide (0 ≤ V.atKey k a ∧ W.atKey k a ≤ V.atKey k a)

theorem passes_ok {D : Count n} {A : ArrayK} {q : ℕ} {V : Ledger n}
    (h : D.passes A q V = true) (k : Fin n) (i : Axis) :
    0 ≤ V.atKey k i ∧ (D.actual A q).atKey k i ≤ V.atKey k i := by
  have l := List.all_eq_true.mp h k (by simp)
  exact of_decide_eq_true (List.all_eq_true.mp l i (axes_mem i))

end Count

namespace Quote
variable (Q : Quote) (L : Layout) (m : L.Sites → ℤ) (A : ArrayK) (q : ℕ)

theorem levels_eq : (Q.count L m).levels A q = Pay.limit L A (quantize q) := by
  funext i
  simp only [Count.levels,spare_eq,zero_eq,Pay.limit]

theorem actual_eq :
    ((Q.count L m).actual A q).atKey = Pay.price L A (quantize q) (Q.offer L m).alloc := by
  funext k i
  simp only [Count.actual,cacheMatrix_eq,cached_eq,levels_eq,Ledger.tabulate_eq,accumulate_eq,
    booked_eq,filterTotal_eq,Pay.price,Pay.ask]
  rfl

theorem ready (h : (Q.count L m).passes A q Q.prices = true) :
    (Q.offer L m).ready A q := by
  refine ⟨valid_assignments _ _ _,fun k i => (Count.passes_ok h k i).1,fun k i => ?_⟩
  rw [← actual_eq]
  exact (Count.passes_ok h k i).2

end Quote
end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
