import N18.Radial.ChartBalanceFlat

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


namespace Form

structure Holds (M : Form Interval) (A : Form ℝ) : Prop where
  a : M.a.Holds A.a
  b : M.b.Holds A.b
  c : M.c.Holds A.c
  d : M.d.Holds A.d
  e : M.e.Holds A.e
  f : M.f.Holds A.f

def least (M : Form Interval) (pos : Bool) : Form ℤ :=
  ⟨M.a.a,M.b.a,if pos then M.c.a else M.c.b,if pos then M.d.a else M.d.b,M.e.a,M.f.a⟩

def test (N : Form ℤ) (l h : ℤ) := N.flat l h || N.strict l h

def check (M : Form Interval) (l h : ℤ) :=
  (M.least true).test l h && (M.least false).test l h

theorem test_ok {N : Form ℤ} {l h : ℤ} (e : N.test l h = true) {z r : ℝ}
    (hz : z ∈ Icc (real l) (real h)) (hr : |r| ≤ 1) :
    0 ≤ N.read.val z r := by
  rcases (Bool.or_eq_true _ _).mp e with x|x
  · exact flat_ok x hz hr
  · exact strict_ok x hz _

theorem Holds.nonneg {M : Form Interval} {A : Form ℝ} (hm : M.Holds A)
    {l h : ℤ} (e : M.check l h = true) {z r : ℝ}
    (hz : z ∈ Icc (real l) (real h)) (hu : 0 ≤ z) (hr : |r| ≤ 1) : 0 ≤ A.val z r := by
  obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp e
  have u := add_le_add hm.a.1 (mul_le_mul_of_nonneg_right hm.b.1 hu)
  have v := mul_le_mul_of_nonneg_right hm.e.1 (sq_nonneg r)
  have w := mul_le_mul_of_nonneg_right hm.f.1 (sq_nonneg z)
  rcases le_total 0 r with f|f
  · have s := mul_le_mul_of_nonneg_right (add_le_add hm.c.1
      (mul_le_mul_of_nonneg_right hm.d.1 hu)) f
    exact (test_ok p hz hr).trans (add_le_add (add_le_add (add_le_add u s) v) w)
  · have s := mul_le_mul_of_nonpos_right (add_le_add hm.c.2
      (mul_le_mul_of_nonneg_right hm.d.2 hu)) f
    exact (test_ok q hz hr).trans (add_le_add (add_le_add (add_le_add u s) v) w)

end Form
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
