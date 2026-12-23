import N18.Radial.ChartBalanceFloor

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Bank Chart.Lattice
open N18.Interpolation.LabelLaw.Ball.Offers (Patch lowPairs)


def Line.atRat (A : Line) (z : ℚ) := A.base + A.slope*z

theorem Line.atRat_ok (A : Line) (z : ℚ) : (A.atRat z:ℝ) = A.val z := by
  simp only [atRat,val,Rat.cast_add,Rat.cast_mul]

def Line.check (A : Line) (l h r : ℚ) :=
  decide (r ≤ A.atRat l ∧ r ≤ A.atRat h)

theorem Line.check_ok {A : Line} {l h r : ℚ} (e : A.check l h r = true) {z : ℝ}
    (hz : z ∈ Icc (l:ℝ) h) : (r:ℝ) ≤ A.val z := by
  obtain ⟨a,b⟩ := of_decide_eq_true e
  rcases le_total 0 (A.slope:ℝ) with f|f
  · apply (Rat.cast_le.mpr a).trans
    rw [atRat_ok]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hz.1 f) _
  · apply (Rat.cast_le.mpr b).trans
    rw [atRat_ok]
    exact add_le_add_right (mul_le_mul_of_nonpos_left hz.2 f) _

namespace Context

def idleTest (C : Context) := C.left.check C.low C.high C.margin &&
  C.right.check C.low C.high C.margin

theorem idleTest_ok {C : Context} (h : C.idleTest = true) : C.Idle := by
  rw [idleTest,Bool.and_eq_true] at h
  intro k hk z hz
  have l := Line.check_ok h.1 hz
  have r := Line.check_ok h.2 hz
  rw [available,income]
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hk.2),
    mul_le_mul_of_nonneg_left r hk.1]

end Context
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
