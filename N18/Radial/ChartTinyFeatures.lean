import N18.Radial.ChartTinyWindow
import N18.Radial.ChartTinyPrecharge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Fixed Fixed.Interval Mesh Bank Phase N18.Interpolation.LabelLaw.Ball.Offers


def positivePart (X : Interval) : Interval := ⟨max 0 X.a,max 0 X.b⟩

theorem positivePart_ok {X : Interval} {x : ℝ} (h : X.Holds x) :
    (positivePart X).Holds (max 0 x) := by
  simp only [Holds,positivePart,mem_Icc,real_max,real_zero]
  exact ⟨max_le_max le_rfl h.1,max_le_max le_rfl h.2⟩

def ascent (l m : ℚ) (z : Interval) :=
  if l = m then one.sub (Series.coefficient l)
  else (positivePart ((z.sub (Series.coefficient l)).mul
    (Series.coefficient (m-l)⁻¹))).cutoff

theorem rise_eq {l m : ℝ} (h : l < m) (z : ℝ) :
    Hats.rise l m z = min 1 (max 0 ((z-l)*(m-l)⁻¹)) := by
  have p := sub_pos.mpr h
  rw [Hats.rise,if_neg h.ne,← div_eq_mul_inv]
  unfold Hats.ramp
  rcases le_total z l with hz|hz
  · rw [max_eq_right (sub_nonpos.mpr hz),max_eq_right (sub_nonpos.mpr (hz.trans h.le)),
        sub_zero,zero_div,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) p.le),
        min_eq_right zero_le_one]
  rw [max_eq_left (sub_nonneg.mpr hz),max_eq_right (div_nonneg (sub_nonneg.mpr hz) p.le)]
  rcases le_total z m with v|v
  · rw [max_eq_right (sub_nonpos.mpr v),sub_zero,min_eq_right ((div_le_iff₀ p).mpr
       (by rw [one_mul]; exact sub_le_sub_right v _))]
  rw [max_eq_left (sub_nonneg.mpr v),show z-l-(z-m)=m-l by ring,div_self p.ne',
    min_eq_left ((le_div_iff₀ p).mpr (by rw [one_mul]; exact sub_le_sub_right v _))]

theorem ascent_ok (l m : ℚ) (h : (l:ℝ) ≤ m) {Z : Interval} {z : ℝ} (hz : Z.Holds z) :
    (ascent l m Z).Holds (Hats.rise l m z) := by
  unfold ascent
  split
  · next e =>
    rw [e,Hats.rise,if_pos rfl]
    exact one_ok.sub (Series.coefficient_ok _)
  · next e =>
    rw [rise_eq (lt_of_le_of_ne h (by exact_mod_cast e))]
    have hm := Series.coefficient_ok (m-l)⁻¹
    rw [Rat.cast_inv,Rat.cast_sub] at hm
    exact (positivePart_ok ((hz.sub (Series.coefficient_ok _)).mul hm)).cutoff

def bump (q : Node) (Z : Interval) := ((ascent q.l q.m Z).sub (ascent q.m q.r Z)).clamp

theorem bump_ok (q : Node) (hq : q.valid = true) {Z : Interval} {R : Frame}
    (hz : Z.Holds (Hats.height R)) : (bump q Z).Holds (q.weight (zed R)) := by
  have k := q.knots hq
  exact ((ascent_ok q.l q.m k.mid hz).sub (ascent_ok q.m q.r k.mid' hz)).clamp
    (q.range hq _)

def sector (Y : Interval) (i : Slot) :=
  ((one.add (Y.flip i.1)).half.mul (Y.cos2.bern i.2)).clamp

theorem sector_ok {Y : Interval} {R : Frame} (hR : Interior R)
    (hy : Y.Holds (x R)) (i : Slot) : (sector Y i).Holds (Phase.slot R i) := by
  apply Holds.clamp _ ⟨slot_nn R i,slot_le R i⟩
  rw [← longitude_eq R] at hy
  rw [hR.regular,Mesh.factor,show Real.cos (longitude R)^4 = (Real.cos (longitude R)^2)^2 by ring]
  have s := one_ok.add (hy.flip i.1)
  have h : (one.add (Y.flip i.1)).Holds
      (if i.1 then 1+Real.cos (longitude R) else 1-Real.cos (longitude R)) := by
    cases e : i.1 <;> simpa [e,sign,sub_eq_add_neg] using s
  exact h.half.mul (bern_ok (cos2_ok hy) i.2)

namespace Window
variable (W : Window)

def azimuth :=
  let J := W.z.normal
  if 0 < J.a then ((W.E.mul W.X).divide J).intersect one.sym else one.sym

def feature (i : Axis) (s b : Bool) :=
  let a := catalogue i.1
  if (s,b) = (a.straight,a.positive) then
    (bump a.node W.z).mul (sector W.azimuth i.2)
  else zero

namespace Holds
variable {W} {T : Tilt} {R : Frame} (g : W.Holds T R)
include g

theorem azimuth : W.azimuth.Holds (Phase.x R) := by
  have u := one_ok.sym (show |Phase.x R| ≤ 1 by rw [← longitude_eq]; exact Real.abs_cos_le_one _)
  unfold Window.azimuth
  dsimp only
  split
  · next h =>
    apply Interval.Holds.inter _ u
    have d := g.z.normal (by rw [abs_of_nonneg (show 0 ≤ Hats.height R from abs_nonneg _)]
                             exact zed_bound R)
    rw [rect_height T.rot R,mul_pow,fold_sq,one_mul] at d
    rw [rect_cos T.rot R]
    exact (g.E.mul g.X).divide d h
  exact u

theorem feature (hR : Interior R) (i : Axis) (s b : Bool) :
    (W.feature i s b).Holds (mark i (tag s b R)) := by
  simp only [Window.feature,mark,Offers.feature,columnValue,tag]
  split
  · exact (bump_ok _ (node_valid _) g.z).mul (sector_ok hR g.azimuth _)
  · exact zero_ok

end Holds
end Window

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
