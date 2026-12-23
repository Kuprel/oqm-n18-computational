import N18.Radial.ChartZone

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


def t := D.θ.sin
def R := D.θ.cos
def root := ((Jet.const 1).sub (D.c.mul D.c)).sqrt
def denom := (Jet.const 1).add ((D.c.scale (sign a)).mul D.t)
def U := (D.c.add (D.t.scale (sign a))).div (D.denom a)
def H := ((D.root.scale (sign a)).mul D.R).div (D.denom a)
def X := ((D.U a).mul D.α.sin).add (((D.H a).mul D.α.cos).mul D.φ.cos)

theorem root_eq (z : Point) : D.root.val z = √(1-D.c.val z^2) := by
  change Real.sqrt (((Jet.const 1).sub (D.c.mul D.c)).val z) = _
  rw [Jet.sub_val,pow_two]
  rfl

theorem R_eq {z : Point} (hz : z ∈ cube Pair) : D.R.val z = √(1-D.t.val z^2) := by
  change Real.cos _ = √(1-Real.sin _^2)
  rw [← Real.cos_sq',Real.sqrt_sq (D.cos_nn hz)]

theorem U_eq (z : Point) : (D.U a).val z = axial (D.c.val z) (D.t.val z) a := by
  rw [U,Jet.div_val]
  rfl

theorem H_eq {z : Point} (hz : z ∈ cube Pair) :
    (D.H a).val z = transverse (D.c.val z) (D.t.val z) a := by
  rw [H,Jet.div_val]
  change sign a*D.root.val z*D.R.val z/_ = _
  rw [D.root_eq,D.R_eq hz]
  rfl

theorem X_eq {z : Point} (hz : z ∈ cube Pair) :
    (D.X a).val z = coord (D.c.val z) (D.t.val z) a (D.α.val z) (D.φ.val z) := by
  rw [coord,← D.H_eq a hz,← D.U_eq]
  rfl

theorem denom_pos (h : D.Good) {z : Point} (hz : z ∈ cube Pair) :
    0 < (D.denom a).val z := by
  have b : |sign a * D.c.val z * D.t.val z| < 1 := by
    rw [abs_mul,abs_mul,show |sign a| = 1 by cases a <;> simp [sign],one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans_lt (h z hz)
  change 0 < 1 + sign a * D.c.val z * D.t.val z
  linarith only [(abs_lt.mp b).1]

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
