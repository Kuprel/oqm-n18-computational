import N18.Radial.ChartMax

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed
open Phase

abbrev ArrayK := Bank.Axis → Bank.Axis → ℤ

def fee (A : ArrayK) (i j : Bank.Axis) : ℤ :=
  if 0 < j.1.val ∧ j.1.val < 9 then ratio (A i j) (den j.1).a else 0

def flat (A : ArrayK) (i j : Bank.Axis) : ℤ :=
  if j.1.val = 0 then A i j else 0

def rate (A : ArrayK) (i : Bank.Axis) := largest (fee A i) axes
def base (A : ArrayK) (i : Bank.Axis) := largest (flat A i) axes

def charges (A : ArrayK) : Bank.Rates := fun i j => real (A i j)

theorem rate_nn (A : ArrayK) (i : Bank.Axis) : 0 ≤ real (rate A i) :=
  real_zero.ge.trans (real_le (max_nn _ _))

theorem base_nn (A : ArrayK) (i : Bank.Axis) : 0 ≤ real (base A i) :=
  real_zero.ge.trans (real_le (max_nn _ _))

theorem charges_ok (A : ArrayK) (h : ∀ i j, 0 ≤ A i j) :
    Bank.Bound (charges A) (fun i => real (rate A i)) (fun i => real (base A i)) := by
  refine ⟨fun i j => real_zero.ge.trans (real_le (h i j)),rate_nn A,base_nn A,?_,?_⟩
  · intro i j hj
    have p := below (flat A i) j
    rw [flat,if_pos hj] at p
    exact real_le p
  · intro i j h₀ h₁
    have p := below (fee A i) j
    rw [fee,if_pos ⟨h₀,h₁⟩] at p
    have u := den_pos j.1 h₀ h₁
    have e : 0 ≤ real (den j.1).a := real_zero.ge.trans (real_le u.le)
    exact (ratio_le u).trans ((mul_le_mul_of_nonneg_right (real_le p) e).trans
      (mul_le_mul_of_nonneg_left (den_ok j).1 (rate_nn A i)))

def words (D E : Bank.Inputs) (R : Interval) : ArrayK :=
  fun i j => positive (coefficients D E R i j).b

theorem nonnegative (D E : Bank.Inputs) (R : Interval) (i j : Bank.Axis) :
    0 ≤ words D E R i j := le_max_left _ _

theorem major {D E : Bank.Inputs} {R : Interval} {r : ℝ} {ps : List Offers.Patch}
    (h : D.test true Offers.lowPairs = true) (g : E.test false ps = true)
    (hr : R.Holds r) (i j : Bank.Axis) :
    Bank.both r ps i j ≤ charges (words D E R) i j :=
  (coefficients_ok h g hr i j).trans (real_le (le_max_right _ _))

end Chart.Fixed
end
end N18.Interpolation.LabelLaw.Ball
