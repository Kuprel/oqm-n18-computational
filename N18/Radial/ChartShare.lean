import N18.Radial.ChartMass

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

structure Share (R : Type) where
  lo : R
  hi : R
  n : ℤ

namespace Share
variable {R : Type} {w : ℤ} {a : Share R}

def good (w : ℤ) (a : Share R) := 0 ≤ a.n ∧ a.n ≤ w

def split (hw : 0 < w) (h : a.good w) : Split R where
  lo := a.lo
  hi := a.hi
  r := mass a.n/mass w
  pos := div_nonneg (mass_nn h.1) (mass_pos hw).le
  cap := (div_le_one (mass_pos hw)).mpr (mass_le h.2)

theorem part (hw : 0 < w) (h : a.good w) :
    (split hw h).r * mass w = mass a.n :=
  div_mul_cancel₀ _ (mass_pos hw).ne'

theorem rest (hw : 0 < w) (h : a.good w) :
    (1-(split hw h).r)*mass w = mass (w-a.n) := by
  rw [sub_mul,one_mul,part hw h,mass_sub]

variable [LinearOrder R]

def allocate (w : ℤ) (a : Share R) (j : R) (x : ℤ) : ℤ :=
  (if a.lo=j then prodUp a.n x else 0) +
  (if a.hi=j then prodUp (w-a.n) x else 0)

theorem alloc_bound (hw : 0 < w) (h : a.good w) (j : R) (x : ℤ) :
    real x * mass w * (split hw h).weights j ≤ mass (a.allocate w j x) := by
  rw [Split.weights,allocate,mass_add,mul_add]
  apply add_le_add
  · change _ * (if a.lo=j then _ else _) ≤ _
    split
    · rw [mul_comm _ (split hw h).r,← mul_assoc,mul_comm (split hw h).r, mul_assoc,
        part hw h,mul_comm]
      exact product _ _
    · rw [mul_zero,mass_zero]
  · change _ * (if a.hi=j then _ else _) ≤ _
    split
    · rw [mul_comm _ (1-(split hw h).r),← mul_assoc,mul_comm (1-(split hw h).r),mul_assoc,
        rest hw h,mul_comm]
      exact product _ _
    · rw [mul_zero,mass_zero]

end Share
end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
