import N18.Radial.ChartBalanceForm

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


namespace Form

def flat (A : Form ℤ) (l h : ℤ) :=
  let a := A.a+min A.e 0
  Quadratic.check A.f (A.b+A.d) (a+A.c) l h &&
  Quadratic.check A.f (A.b-A.d) (a-A.c) l h

theorem flat_ok {A : Form ℤ} {l h : ℤ} (e : A.flat l h = true)
    {z r : ℝ} (hz : z ∈ Icc (real l) (real h)) (hr : |r| ≤ 1) :
    0 ≤ A.read.val z r := by
  obtain ⟨b,c⟩ := (Bool.and_eq_true _ _).mp e
  have p := Quadratic.check_ok b hz
  have q := Quadratic.check_ok c hz
  simp only [quadratic,Int.cast_add,Int.cast_sub,Int.cast_min,Int.cast_zero] at p q
  have t : min (A.e:ℝ) 0 ≤ (A.e:ℝ)*r^2 := by
    rcases le_total 0 (A.e:ℝ) with k|k
    · exact (min_le_right _ _).trans (mul_nonneg k (sq_nonneg r))
    · have a := pow_le_pow_left₀ (abs_nonneg _) hr 2
      rw [sq_abs,one_pow] at a
      exact (min_le_left _ _).trans (by simpa only [mul_one] using mul_le_mul_of_nonpos_left a k)
  have s := mul_nonneg (sub_nonneg.mpr (abs_le.mp hr).2) q
  have u := mul_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp hr).1) p
  apply read_nn
  simp only [cast,val]
  linarith only [t,s,u]

end Form
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
