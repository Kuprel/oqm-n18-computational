import N18.Radial.ChartTinyDeltaShade
import N18.Radial.ChartTinyDeltaCurrentProof

namespace N18.Radial.TinyNative.Delta


namespace Shade
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny

theorem choose_eq (U : Cells) (ps : List Vane.Pane) (b : Bool) :
    let d := Current.base U ps
    choose d (Current.grid d U) (ps.map (Current.slice d)) b = slow U ps b := by
  simp only [choose,slow,Current.quote_eq]

theorem prepare_eq (U : Cells) (ps : List Vane.Pane) :
    prepare U ps = prepared U ps := by
  simp only [prepare,prepared,show Current.common (Current.numbers U ps) = Current.base U ps from rfl,choose_eq]

end Shade
end N18.Radial.TinyNative.Delta
