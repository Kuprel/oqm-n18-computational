import N18.Radial.ChartAsk

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

open Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

def convertUnits (x : ℤ) := (x:ℝ) / ((Fixed.unit:ℝ)*Fixed.Circle.scale)

theorem convert_le {x y : ℤ} (h : x ≤ y) : convertUnits x ≤ convertUnits y :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (mul_pos unit_cast Circle.scale_pos).le

theorem convert_add (x y : ℤ) :
    convertUnits (x+y) = convertUnits x + convertUnits y := by
  simp only [convertUnits,Int.cast_add,add_div]

theorem convert_mul (x y : ℤ) : convertUnits (x*y) = real x * mass y := by
  rw [convertUnits,Int.cast_mul,real,mass,div_mul_div_comm]

variable {R : Type} (S : L.Sites → Share R) (V : R → Bank.Axis → ℤ)

def numerator (p : L.Sites) :=
  dotWord L p (V (S p).lo) * (S p).n +
  dotWord L p (V (S p).hi) * (L.weight57 p - (S p).n)

variable {A : ArrayK} {r : ℝ} {ps : List Patch} (h : Matrix A r ps)
    {v : R → Bank.Axis → ℝ} (hv : ∀ k i, 0 ≤ V k i)
    (hm : ∀ k i, v k i ≤ real (V k i))

include hv hm
theorem node_cost (p : L.Sites) (k : R) :
    (system L h).kernel.price v p k ≤ mass (L.weight57 p) * real (dotWord L p (V k)) := by
  apply le_trans _ (dotWord_ok L p (v:=V k) (V:=fun i => real (V k i))
    (fun i => real_zero.ge.trans (real_le (hv k i))) (fun i => le_rfl))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm k i) (L.columns_pos p i)

theorem cost_ok (hs : valid L S) (p : L.Sites) :
    (system L h).cost v (assigned L S hs) p ≤ convertUnits (numerator L S V p) := by
  have a := mul_le_mul_of_nonneg_left (node_cost L V h hv hm p (S p).lo)
    (assigned L S hs p).pos
  have b := mul_le_mul_of_nonneg_left (node_cost L V h hv hm p (S p).hi)
    (sub_nonneg.mpr (assigned L S hs p).cap)
  rw [← mul_assoc,assigned,Share.part] at a
  rw [← mul_assoc,assigned,Share.rest] at b
  rw [numerator,convert_add,convert_mul,convert_mul,mul_comm (real _),mul_comm (real _)]
  exact add_le_add a b

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
