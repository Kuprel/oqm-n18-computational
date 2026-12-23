import N18.Radial.ChartLatitudeMeridianMintRegion
import N18.Radial.ChartLatitudeMeridianRange13464
import N18.Radial.ChartLatitudeMeridianRange13468

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.ChartLatitudeMeridianEast
open Mesh Tiny.Focus Tiny.Focus.LatitudeBand.Grid


open ChartLatitudeMeridianRange13464 in
theorem left : Area.Done 8208 10260 5000 5108 :=
  Joint.Minted.region (P := ChartLatitudeMeridianRange13464.box) rfl (by decide)
    ((Joint.Minted.mint_eq _ _ _ _ _).symm.trans ChartLatitudeMeridianRange13464.accepted) ChartLatitudeMeridianRange13464.rates
    (fun t _ => Ledger.selected_valid Ledger.LowRows.valid ChartLatitudeMeridianRange13464.hints t)

open ChartLatitudeMeridianRange13468 in
theorem right : Area.Done 8208 10260 5108 5216 :=
  Joint.Minted.region (P := ChartLatitudeMeridianRange13468.box) rfl (by decide)
    ((Joint.Minted.fly_eq _ _ _ _ _).symm.trans ChartLatitudeMeridianRange13468.accepted) ChartLatitudeMeridianRange13468.rates
    (fun t _ => Ledger.selected_valid Ledger.LowRows.valid ChartLatitudeMeridianRange13468.hints t)

theorem done : Area.Done 8208 10260 5000 5216 := Area.across left right


end Chart.First.Inland.ChartLatitudeMeridianEast
end
end N18.Interpolation.LabelLaw.Ball
