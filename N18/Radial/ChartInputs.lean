import N18.Radial.ChartWords

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open Phase N18.Interpolation.LabelLaw.Ball.Offers

def inc (q : Patch) (i : Fin 22) : ℚ :=
  (if i = index (left q) then (q.a+q.b+q.c)*q.v.mass else 0) +
    (if i = index (right q) then (q.a+q.b+q.c)*q.u.mass else 0)

def sumInc (i : Fin 22) : List Patch → ℚ
  | [] => 0
  | q::ps => inc q i + sumInc i ps

structure Inputs where
  amounts : Array ℕ
  pairs : Array Word

namespace Inputs

def amount (D : Inputs) (i : Fin 22) := D.amounts[i.val]?.getD 0

def word (D : Inputs) (i j : Fin 22) := D.pairs[22*i.val+j.val]?.getD ⟨0,0,0,0⟩

def test (D : Inputs) (k : Bool) (ps : List Patch) :=
  (D.amounts.size == 22 && D.pairs.size == 484) &&
  (List.finRange 22).all fun i =>
    close57 (D.amount i) (sumInc i ps) &&
    (List.finRange 22).all fun j => (D.word i j).check (packed k ps i j)

theorem sound {D : Inputs} {k : Bool} {ps : List Patch} (h : D.test k ps = true)
    (i : Fin 22) :
    close57 (D.amount i) (sumInc i ps) = true ∧ ∀ j : Fin 22,
      (D.word i j).check (packed k ps i j) = true := by
  rw [test,Bool.and_eq_true] at h
  have hi := List.all_eq_true.mp h.2 i (by simp)
  rw [Bool.and_eq_true] at hi
  exact ⟨hi.1,fun j => List.all_eq_true.mp hi.2 j (by simp)⟩

end Inputs
end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball
