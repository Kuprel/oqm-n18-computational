import N18.Radial.ChartSites

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

variable (L : Layout)

def totalHeight (i : Fin 13) (j : Fin (L.rows i + 1)) : Interval :=
  let c := L.central i j.val
  let e := L.adjust i j.val
  (if 0 < j.val then c.add e else Interval.block 0).add
    (if j.val < L.rows i then c.sub e else Interval.block 0)

theorem height_ok (i : Fin 13) (j : Fin (L.rows i + 1)) :
    (L.totalHeight i j).Holds (L.heightWeight i j) := by
  have c := L.central_ok i (Nat.le_of_lt_succ j.isLt)
  have e := L.adjust_ok i (Nat.le_of_lt_succ j.isLt)
  have u := Interval.block_ok 0
  rw [Int.cast_zero] at u
  unfold totalHeight heightWeight
  apply Interval.Holds.add
  · split
    · exact c.add e
    · exact u
  · split
    · exact c.sub e
    · exact u

def cover (y d : ℤ) := max 1 (up (y*65536) d)

theorem cover_ok (y : ℤ) {d : ℤ} (hd : 0 < d) :
    real y / (d:ℝ) ≤ (val (cover y d):ℝ) := by
  have l := le_up (y*65536) hd
  have r := mul_le_mul_of_nonneg_right
    (Int.cast_le (R:=ℝ) |>.mpr (le_max_right 1 (up (y*65536) d))) (Int.cast_pos.mpr hd).le
  have p := l.trans r
  rw [Int.cast_mul,Int.cast_ofNat] at p
  have s : (Fixed.Circle.scale:ℝ) = 65536*(unit:ℝ) := by norm_num [Fixed.Circle.scale,unit]
  rw [real,val,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,div_div,
    div_le_div_iff₀ (mul_pos unit_cast (Int.cast_pos.mpr hd)) scale_pos,s]
  rw [mul_comm (unit:ℝ) (d:ℝ),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right p unit_cast.le

def weight57 (k : L.Sites) :=
  cover (L.totalHeight k.2.1.1 k.2.1.2).b (L.divisor k.2.2)

def weight (k : L.Sites) : ℝ := val (L.weight57 k)

theorem weights : L.grid.Valid L.weight := by
  refine ⟨L.partition,fun k => ?_,fun k => ?_⟩
  · have h : (0:ℤ) < L.weight57 k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    unfold weight val
    push_cast
    exact div_pos (Int.cast_pos.mpr h) scale_pos
  · rw [L.area]
    have h := cover_ok (L.totalHeight k.2.1.1 k.2.1.2).b
      (show 0 < (L.divisor k.2.2:ℤ) by exact_mod_cast L.positive _)
    rw [Int.cast_natCast] at h
    exact (div_le_div_of_nonneg_right (L.height_ok _ _).2 (Nat.cast_nonneg _)).trans h

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball
