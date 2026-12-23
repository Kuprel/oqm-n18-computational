import N18.Radial.ChartIntegerMinimum

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


structure Form (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  f : α

namespace Form

def val (A : Form ℝ) (z r : ℝ) :=
  A.a + A.b*z + (A.c+A.d*z)*r + A.e*r^2 + A.f*z^2

def cast (A : Form ℤ) : Form ℝ := ⟨A.a,A.b,A.c,A.d,A.e,A.f⟩
def read (A : Form ℤ) : Form ℝ :=
  ⟨real A.a,real A.b,real A.c,real A.d,real A.e,real A.f⟩

def u (A : Form ℤ) := 4*A.e*A.f-A.d^2
def v (A : Form ℤ) := 4*A.e*A.b-2*A.c*A.d
def w (A : Form ℤ) := 4*A.e*A.a-A.c^2
def strict (A : Form ℤ) (l h : ℤ) := decide (0 < A.e) && Quadratic.check A.u A.v A.w l h

theorem read_nn (A : Form ℤ) (z r : ℝ) (h : 0 ≤ A.cast.val z r) :
    0 ≤ A.read.val z r := by
  have t : A.read.val z r = A.cast.val z r / (unit:ℝ) := by
    simp only [val,read,cast,real]
    ring
  rw [t]
  exact div_nonneg h unit_cast.le

theorem strict_ok {A : Form ℤ} {l h : ℤ} (e : A.strict l h = true)
    {z : ℝ} (hz : z ∈ Icc (real l) (real h)) (r : ℝ) :
    0 ≤ A.read.val z r := by
  rw [strict,Bool.and_eq_true,decide_eq_true_eq] at e
  have p : 0 < (A.e:ℝ) := by exact_mod_cast e.1
  have b := Quadratic.check_ok e.2 hz
  apply read_nn
  apply nonneg_of_mul_nonneg_right _ p
  simp only [quadratic,u,v,w,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_pow] at b
  simp only [cast,val]
  linarith only [b,sq_nonneg (2*(A.e:ℝ)*r+A.c+A.d*z)]

end Form
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
