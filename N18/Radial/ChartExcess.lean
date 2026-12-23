import N18.Radial.ChartDot

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

open Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

def dWord (a : Bank.Axis) := (Fixed.den a.1).b

def zWord (a : Bank.Axis) := if a.1.val = 0 then Fixed.unit else 0

theorem z_ok (a : Bank.Axis) : real (zWord a) = Bank.equator a := by
  unfold zWord Bank.equator
  split <;> first | exact real_one | exact real_zero

def excess (p : L.Sites) :=
  prodUp (L.weight57 p) (positive (dotWord L p dWord - (nominalAt L p).a))

def zeroCharge (p : L.Sites) := prodUp (L.weight57 p) (dotWord L p zWord)

theorem zero_bound (p : L.Sites) :
    (∑ a, Bank.equator a * H L p a) ≤ mass (zeroCharge L p) := by
  have m := dotWord_ok L p (v:=zWord) (V:=Bank.equator)
    (by intro a; unfold Bank.equator; split <;> norm_num) (fun a => (z_ok a).ge)
  simp only [mul_comm (H L p _)] at m
  exact m.trans (product _ _)

theorem excess_bound (p : L.Sites) :
    Bank.residual (H L p) (L.payload p) ≤ mass (excess L p) := by
  have m := dotWord_ok L p (v:=dWord) denom_nn (fun a => (den_ok a).2)
  simp only [mul_comm (H L p _)] at m
  have hn := (mass_pos (weight_pos L p)).le
  refine le_trans ?_ (product _ _)
  rw [Bank.residual,target_weight,positive,real_max,real_zero,real_sub]
  apply max_le
  · exact mul_nonneg hn (le_max_left _ _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hn)
    rw [mul_sub]
    exact sub_le_sub m (mul_le_mul_of_nonneg_left (target_ok L p).1 hn)

def extra := ∑ p, excess L p
def zeroTotal := ∑ p, zeroCharge L p

theorem extra_ok :
    (∑ p, Bank.residual (H L p) (L.payload p)) ≤ mass (extra L) := by
  rw [extra,mass_sum]
  exact sum_le_sum fun p _ => excess_bound L p

theorem zero_ok :
    (∑ p, ∑ a, Bank.equator a * H L p a) ≤ mass (zeroTotal L) := by
  rw [zeroTotal,mass_sum]
  exact sum_le_sum fun p _ => zero_bound L p

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
