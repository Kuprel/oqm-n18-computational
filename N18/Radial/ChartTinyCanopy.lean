import N18.Radial.ChartTinyKink

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


theorem reflect_rise {l u a b w x t : ℝ} (hx : x ∈ Icc l u) (ha : 0 ≤ a)
    (hab : a ≤ b) (h0 : 0 ≤ x) (ht : |t| ≤ w) :
    2*Hats.rise a b l - leak l u b w/(b-a) ≤ Hats.rise a b |x+t| + Hats.rise a b |x-t| ∧
    Hats.rise a b |x+t| + Hats.rise a b |x-t| ≤ 2*Hats.rise a b u + leak l u a w/(b-a) := by
  rcases hab.eq_or_lt with h|h
  · simp only [Hats.rise,h,if_true,sub_self,div_zero,sub_zero,add_zero,two_mul,and_self]
    exact le_rfl
  have m := Cap.rise_mono h.le hx.1
  have n := Cap.rise_mono h.le hx.2
  have A := reflect_ramp hx ha h0 ht
  have B := reflect_ramp hx (ha.trans hab) h0 ht
  constructor
  · refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 2)) _) ?_
    simp only [Hats.rise,if_neg h.ne]
    have hb := sub_pos.mpr h
    field_simp
    linarith only [A.1,B.2]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left n (by norm_num : (0:ℝ) ≤ 2)) _)
  simp only [Hats.rise,if_neg h.ne]
  have hb := sub_pos.mpr h
  field_simp
  linarith only [A.2,B.1]

def overflow (l u a w : ℚ) :=
  max 0 (w-max (l-a) (a-u)) + max 0 (w-(l+a))

def canopy (s b : Bool) (l u w : ℚ) (i : KeyId) : ℚ :=
  let k := catalogue i
  if (s,b)=(k.straight,k.positive) then
    max 0 (Pole.rise k.l k.m u - Pole.rise k.m k.r l +
      (overflow l u k.l w/(k.m-k.l)+overflow l u k.r w/(k.r-k.m))/2) else 0

theorem canopy_nn (s b : Bool) (l u w : ℚ) (i : KeyId) : 0 ≤ canopy s b l u w i := by
  unfold canopy
  dsimp only
  split
  · exact le_max_left _ _
  exact le_rfl

theorem canopy_ok (s b : Bool) {l u w : ℚ} {x t : ℝ}
    (hx : x ∈ Icc (l:ℝ) u) (h0 : 0 ≤ x) (ht : |t| ≤ w) (i : KeyId) :
    Bank.hat i s b |x+t| + Bank.hat i s b |x-t| ≤ 2*(canopy s b l u w i:ℝ) := by
  have h := Lattice.hats i
  have a := (reflect_rise hx h.left h.mid h0 ht).2
  have c := (reflect_rise hx (h.left.trans h.mid) h.mid' h0 ht).1
  unfold Bank.hat canopy
  dsimp only
  split
  · simp only [Hats.hat,Rat.cast_max,Rat.cast_add,Rat.cast_div,Rat.cast_sub,
      Rat.cast_ofNat,Rat.cast_zero,Pole.rise_eq,overflow]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]
    apply le_max_of_le_right
    unfold leak at a c
    linarith only [a,c]
  simp

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
