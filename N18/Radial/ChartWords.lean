import N18.Radial.ChartCoeffs

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open Phase N18.Interpolation.LabelLaw.Ball.Offers

def packed (k : Bool) (ps : List Patch) (i j : Fin 22) :=
  (lookup k i j ps).plus (lookup k j i ps)

theorem packed_eq (k : Bool) (ps : List Patch) (i j : Axis) :
    (packed k ps i.1 j.1).eval i.2 j.2 = rates k ps i j + rates k ps j i := by
  rw [packed,Coeff.eval_plus,lookup_eq k i j]
  have e := lookup_eq k j i ps
  have flip (x : Coeff) (a b : Slot) : x.eval a b = x.eval b a := by
    have t : linearSlot a.2 b.2 = linearSlot b.2 a.2 := by unfold linearSlot; ring
    have u : squareSlot a.2 b.2 = squareSlot b.2 a.2 := by
      unfold squareSlot
      simp only [or_comm,Nat.mul_comm]
    rw [Coeff.eval,Coeff.eval,t,u]
    simp only [eq_comm (a:=a.1)]
  rw [flip _ i.2 j.2,e]

theorem both_packed (ps : List Patch) (r : ℝ) (i j : Axis) :
    both r ps i j = blend r ((packed true lowPairs i.1 j.1).eval i.2 j.2)
      ((packed false ps i.1 j.1).eval i.2 j.2) := by
  rw [packed_eq _ _ i j,packed_eq _ _ i j,both,rule,rule]
  unfold blend
  ring

structure Word where
  same : ℕ
  diff : ℕ
  linear : ℕ
  square : ℕ

def close57 (n : ℕ) (x : ℚ) :=
  decide (0 ≤ x ∧ x ≤ 32 ∧ (n:ℚ)-1 ≤ x*144115188075855872 ∧ x*144115188075855872 ≤ n+1)

def Word.check (x : Word) (y : Coeff) :=
  close57 x.same y.same && close57 x.diff y.diff &&
    close57 x.linear y.linear && close57 x.square y.square

end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball
