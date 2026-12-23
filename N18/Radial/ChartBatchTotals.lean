import N18.Radial.ChartBatchCount

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


namespace Quote
variable (Q : Quote) (L : Layout) (m : L.Sites → ℤ)

theorem gross_eq (e : Q.upper = true) :
    (Q.count L m).gross = Pay.total L (Q.offer L m).alloc Q.prices.atKey Q.G m := by
  let b := Pay.spend L (Q.offer L m).alloc Q.prices.atKey Q.G m
  have h (u p) : (Q.step L m u p).gross = u.gross + b p := by
    simp only [step,add,e,if_true]
    exact congrArg (u.gross + ·) (Atom.spend_eq m p (Q.offer L m).alloc Q.prices.atKey Q.G)
  exact (walk_sum L _ _ Count.gross b h).trans (zero_add _)

theorem test_all (e : (Q.count L m).errors = 0) (p : L.Sites) :
    Q.test (make L m p) (Q.part (make L m p)) = true := by
  let f (p : L.Sites) := if Q.test (make L m p) (Q.part (make L m p)) then (0:ℤ) else 1
  have h (u p) : (Q.step L m u p).errors = u.errors + f p := rfl
  have l : (Q.count L m).errors = ∑ p, f p :=
    (walk_sum L _ _ Count.errors f h).trans (zero_add _)
  have g (v : L.Sites) (_ : v ∈ Finset.univ) : 0 ≤ f v := by
    unfold f
    split <;> decide
  have k := (Finset.sum_eq_zero_iff_of_nonneg g).mp (l.symm.trans e) p (Finset.mem_univ _)
  simpa [f] using k

theorem enough (b : Q.upper = false) (e : (Q.count L m).errors = 0) :
    (Q.offer L m).enough := by
  intro p
  have t := Q.test_all L m e p
  simp only [test,b,Bool.false_eq_true,if_false,decide_eq_true_eq] at t
  rw [← Atom.numerator_eq m p (Q.offer L m).alloc (Q.offer L m).prices]
  exact t

theorem tested (s l : ℕ) (b : Q.upper = true) (e : (Q.count L m).errors = 0)
    (h : fits s l Q.gamma (Q.count L m).gross = true) :
    (Q.offer L m).tested s l Q.gamma := by
  rw [gross_eq _ _ _ b] at h
  refine ⟨fun p => ?_,h⟩
  have t := Q.test_all L m e p
  simp only [test,b,if_true,decide_eq_true_eq] at t
  exact t

end Quote
end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
