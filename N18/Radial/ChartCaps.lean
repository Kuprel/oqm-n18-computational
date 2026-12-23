import N18.Radial.ChartColumns

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

open Phase N18.Interpolation.LabelLaw.Ball.Offers
variable (L : Layout)

theorem tile_gap (v : L.Cells) :
    (L.grid.tile v).b - (L.grid.tile v).a = L.dy v.2.1.1 := L.yGap _ _

theorem tile_range (v : L.Cells) :
    (z v.2.1.1.val:ℝ) ≤ sin (L.grid.tile v).a ∧
      sin (L.grid.tile v).b ≤ (z (v.2.1.1.val+1):ℝ) :=
  ⟨(L.height_range v.2.1.1 v.2.1.2.isLt.le).1,
    (L.height_range v.2.1.1 v.2.1.2.isLt).2⟩

theorem top_bound (v : L.Cells) (u : Bool) :
    sin (L.grid.tile v).b ≤
    min 1 (sin (chooseSide (L.grid.tile v).a (L.grid.tile v).b u)+L.dy v.2.1.1) := by
  refine le_min (sin_le_one _) ?_
  cases u
  · have h := abs_sin_sub_sin_le (L.grid.tile v).b (L.grid.tile v).a
    rw [L.tile_gap,abs_of_pos (L.dy_pos _)] at h
    exact sub_le_iff_le_add'.mp (abs_le.mp h).2
  · exact le_add_of_nonneg_right (L.dy_pos _).le

theorem boost_ok (v : L.Cells) (q : Node) (u : Bool) (hq : (q.l:ℝ) < q.m) :
    (L.grid.tile v).upperRise q.l q.m (chooseSide (L.grid.tile v).a (L.grid.tile v).b u) ≤
      L.boost v.2.1.1 q (chooseSide (L.grid.tile v).a (L.grid.tile v).b u) := by
  rw [Tile.upperRise,L.tile_gap,boost]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (L.top_bound v u) (sq_nonneg _))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hq.le)))

theorem cap_value {v : L.Cells} {s b : Bool} (h : L.grid.kind v = (s,b))
    (q : Node) (r : Slot) (u w : Bool) (x y : ℝ)
    (e : chooseSide x y u ≤ L.slope v.2.1.1 q
      (chooseSide (L.grid.tile v).a (L.grid.tile v).b u)) :
    (L.grid.tile v).capAt r x y u w ≤
      L.grid.sample (fun k => L.columns k s b q r) L.weight v u w := by
  rw [L.sample_eq h,Tile.capAt]
  exact mul_le_mul_of_nonneg_right e (add_nonneg (factor_nn _ _) (by positivity))

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball
