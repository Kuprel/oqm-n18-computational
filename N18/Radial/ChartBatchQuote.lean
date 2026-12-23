import N18.Radial.ChartBatchCharges
import N18.Radial.ChartBalanceVerified

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


namespace Quote
variable (Q : Quote) (L : Layout) (m : L.Sites → ℤ) (A : ArrayK) (q : ℕ)

def bottom :=
  let B := Q.count L m
  (!Q.upper && decide (B.errors = 0)) && B.passes A q Q.prices

def top (s l : ℕ) :=
  let B := Q.count L m
  (Q.upper && decide (B.errors = 0)) && fits s l Q.gamma B.gross && B.passes A q Q.prices

theorem bottom_ok (h : Q.bottom L m A q = true) :
    (Q.offer L m).ready A q ∧ (Q.offer L m).enough := by
  simp only [bottom,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact ⟨Q.ready L m A q h.2,Q.enough L m h.1.1 h.1.2⟩

theorem top_ok (s l : ℕ) (h : Q.top L m A q s l = true) :
    (Q.offer L m).ready A q ∧ (Q.offer L m).tested s l Q.gamma := by
  simp only [top,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨Q.ready L m A q h.2,Q.tested L m s l h.1.1.1 h.1.1.2 h.1.2⟩

end Quote
end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
