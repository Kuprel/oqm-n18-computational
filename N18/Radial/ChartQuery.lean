import N18.Radial.ChartLimits

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

variable {R : Type} [Fintype R] [LinearOrder R]

def cumulative (D : R → Bank.Axis → ℤ) (b : Bool) (k : R) (a : Bank.Axis) :=
  ∑ j, if j < k ∨ (j = k ∧ b = true) then D j a else 0

theorem cumulative_ok (D : R → Bank.Axis → ℤ) (b : Bool) (k : R) (a : Bank.Axis) :
    Factors.running (fun j x => mass (D j x)) b k a = mass (cumulative D b k a) := by
  rw [cumulative,mass_sum,Factors.running]
  apply sum_congr rfl
  intro j _
  unfold wins
  split <;> simp [mass_zero]

def capped (A : ArrayK) (i j : Bank.Axis) := if j.1.val < 9 then A i j else 0

def free (A : ArrayK) (i j : Bank.Axis) := if j.1.val < 9 then 0 else A i j

def query (A : ArrayK) (z u : Bank.Axis → ℤ) (i : Bank.Axis) :=
  min (up (∑ j, capped A i j*u j) Fixed.Circle.scale) (z i) +
    up (∑ j, free A i j*u j) Fixed.Circle.scale

theorem capped_ok (A : ArrayK) (i j : Bank.Axis) :
    Bank.north (charges A) i j = real (capped A i j) := by
  simp only [Bank.north,charges,capped]
  split <;> simp only [real_zero]

theorem free_ok (A : ArrayK) (i j : Bank.Axis) :
    Bank.south (charges A) i j = real (free A i j) := by
  simp only [Bank.south,charges,free]
  split <;> simp only [real_zero]

theorem query_ok {A : ArrayK} (L : Lattice.Layout) {r : ℝ} {ps : List Offers.Patch}
    (h : Matrix A r ps) (z u : Bank.Axis → ℤ) (i : Bank.Axis) :
    (system L h).query (fun j => mass (u j)) (fun j => real (z j)) i ≤ real (query A z u i) := by
  change min (∑ j, Bank.north (charges A) i j * mass (u j)) (real (z i)) +
    (∑ j, Bank.south (charges A) i j * mass (u j)) ≤ _
  simp only [query,real_add,real_min,capped_ok,free_ok]
  exact add_le_add (min_le_min (dot_le _ _) le_rfl) (dot_le _ _)

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
