import N18.Radial.ChartTinyFocusOpposite
import N18.Radial.ChartTinyFocusCharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta Fixed Fixed.Interval
set_option maxRecDepth 3000
set_option maxHeartbeats 550000

namespace Patch

variable {B : Patch} {g : Base} {T : Tilt} {x : Table}

variable {Q : Scenario} {r : TinyNative.Delta.Rates} {v : Axis → ℝ}

def cost (B : Patch) (g : Base) (r : TinyNative.Delta.Rates) :=
  Shifted.charge B.cell g r (B.point g)

theorem cost_slope (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hg : B.Good)
    (hv : ∀ i, Tiny.partner i → v i = 0) (hx : x ∈ B.slab.points Q.T) :
    ((B.cost g r).slope:ℝ) * B.L.y Q.T x.1.1 ≤ Q.residual v x := by
  refine B.L.rate_bound hg.1 hx.1 hx.2.1 hv ?_
  simp only [cost,Shifted.charge,Arch.rat_eq,Fast.Word.a_ok,Fast.Word.prod_ok]
  exact ((den_ok h B.L.choice).mul (rate_ok h k hg hx)).1

theorem cost_start (h : Arch.Setup g T) (hg : B.Good)
    (hx : x ∈ B.slab.points T) (r : TinyNative.Delta.Rates) :
    ((B.cost g r).start:ℝ) ≤ B.L.y T x.1.1 := by
  simp only [cost,Shifted.charge,Rat.cast_max,Rat.cast_div,Arch.rat_eq,Fast.Word.a_ok,
    Fast.Word.b_ok]
  refine max_le hx.2.2.1.1.le ?_
  have ht := den_ok h B.L.choice
  have hy := (B.L.y_mem hg.1 hx.1).1
  rw [show B.cell.a = B.L.choice from rfl,div_le_iff₀ ((T.den_pos B.L.choice).trans_le ht.2),mul_comm]
  refine (shift_ok h hg hx).1.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht.2 hy.le)
  rw [← B.L.lead hg.1 hx.1]
  exact le_add_of_nonneg_left hx.1.2.1.1

theorem cost_floor (h : Arch.Setup g Q.T) (k : Arch.Prepared r Q) (hg : B.Good)
    (hv : ∀ i, Tiny.partner i → v i = 0) (hx : x ∈ B.slab.points Q.T) :
    ((B.cost g r).floor:ℝ) ≤ Q.residual v x := by
  have hz : 0 ≤ Q.residual v x := by
    rw [B.L.residual hg.1 hx.1 hx.2.1 hv]
    exact add_nonneg (le_max_left ..) (le_max_left ..)
  simp only [cost,Shifted.charge,Rat.cast_mul,Rat.cast_ofNat]
  by_cases d : 0 < rat (B.cell.shift g (B.point g)).a
  · rw [if_pos d]
    simp only [Rat.cast_zero,Rat.cast_max,Rat.cast_min,Arch.rat_eq,Fast.Word.a_ok]
    by_cases t : 0 ≤ min (real (B.cell.rate g r (B.point g)).interval.a)
        (B.cell.opposite g r (B.point g):ℝ)
    · rw [max_eq_right t]
      exact B.L.offset_bound hg.1 hx.1 hx.2.1 hv (shift_ok h hg hx).1 t
        (min_le_of_left_le (rate_ok h k hg hx).1) (min_le_of_right_le (opposite_ok h k hg hx))
    rw [max_eq_left (le_of_not_ge t),mul_zero]
    exact hz
  rw [if_neg d,Rat.cast_zero,mul_zero]
  exact hz

end Patch

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
