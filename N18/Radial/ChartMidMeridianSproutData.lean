import N18.Radial.ChartMidMeridianSproutTag

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus.LatitudeBand.Grid.Side.Cove
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian

set_option maxRecDepth 8192
set_option maxHeartbeats 950000


open N18.Radial.TinyNative.Delta.Meridian.Sprout

theorem item_case (D : TinyNative.Key → TinyNative.Node) (g : Base) (r : TinyNative.Delta.Rates) (z : Sprout.Parcel) :
    item (Quick.Outline.family D) g r (Quick.Forge.sheets r g) z =
      Meter.fill (Shifted.prepare D g r z.base z.level) := by
  simp only [item,Quick.Forge.choice_eq,Meridian.Span.pane_eq,Meridian.Span.charge_eq,
    Meridian.Table.fill_eq]
  rfl

theorem item_eq (g : Base) (r : TinyNative.Delta.Rates) (B : Patch) :
    item (Quick.Outline.family Pole.Native.table) g r (Quick.Forge.sheets r g) (tag B) =
      Side.sheet g r B := item_case _ _ _ _

theorem book_eq (g : Base) (r : TinyNative.Delta.Rates) (zs : List Patch) :
    Sprout.book Pole.Native.table g r (zs.map tag) = zs.map (Side.sheet g r) := by
  simp only [Sprout.book,List.map_map,Function.comp_def,item_eq]

theorem reduce_eq (g : Base) (r : TinyNative.Delta.Rates) (p : Axis → ℚ)
    (zs : List Patch) :
    Sprout.reduce (Coupon.ready (Meter.series p)) (zs.map tag) (zs.map (Side.sheet g r)) =
      (zs.filter (choose g r p)).map tag := by
  unfold Sprout.reduce
  induction zs with
  | nil => rfl
  | cons B zs ih =>
    rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.filterMap_cons,
      List.filter_cons,ih]
    by_cases h : Meter.bucketWidth (Meter.series p) (Side.sheet g r B) = 0 <;>
      simp [Coupon.width_eq,choose,charged,h]

theorem stock_eq (g : Base) (r : TinyNative.Delta.Rates) (p : Axis → ℚ) (W : Walk) :
    stock g (tracks W) p (Meter.arrange (sheets g r W)) = (active g r p W).map tag := by
  rw [stock, parcels_eq]
  simp only [Meter.arrange,sheets_eq,List.map_map,Function.comp_def]
  exact reduce_eq g r p _

end Chart.Tiny.Focus.LatitudeBand.Grid.Side.Cove
end
end N18.Interpolation.LabelLaw.Ball
