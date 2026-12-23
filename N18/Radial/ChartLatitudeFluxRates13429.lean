import N18.Radial.ChartLatitudeFluxNextRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

namespace Rates13429

def box : PatchBox := ⟨4104/1000000,6156/1000000,5108/1000000,5216/1000000⟩

def hints : Array SliceIndex := #[
  ⟨57,16⟩, ⟨58,16⟩, ⟨59,16⟩, ⟨60,16⟩, ⟨61,16⟩, ⟨62,16⟩, ⟨63,16⟩, ⟨64,16⟩, ⟨65,16⟩, ⟨66,16⟩, ⟨67,16⟩, ⟨68,16⟩, ⟨69,16⟩, ⟨71,15⟩, ⟨72,15⟩, ⟨73,15⟩, ⟨74,15⟩, ⟨75,15⟩, ⟨76,15⟩, ⟨77,15⟩, ⟨78,15⟩, ⟨79,15⟩, ⟨80,15⟩, ⟨81,15⟩, ⟨82,15⟩, ⟨83,15⟩, ⟨84,15⟩, ⟨85,15⟩, ⟨86,15⟩, ⟨87,15⟩, ⟨88,15⟩, ⟨89,15⟩, ⟨90,15⟩, ⟨91,15⟩, ⟨92,15⟩, ⟨93,15⟩, ⟨94,15⟩, ⟨95,15⟩, ⟨96,15⟩, ⟨97,15⟩, ⟨98,15⟩, ⟨99,15⟩, ⟨99,16⟩, ⟨100,16⟩, ⟨101,16⟩, ⟨102,16⟩, ⟨103,16⟩, ⟨104,16⟩, ⟨105,16⟩, ⟨106,16⟩, ⟨107,16⟩, ⟨108,16⟩, ⟨109,16⟩, ⟨110,16⟩, ⟨111,16⟩, ⟨112,16⟩, ⟨113,16⟩, ⟨114,16⟩, ⟨115,16⟩, ⟨116,16⟩, ⟨117,16⟩, ⟨118,16⟩, ⟨119,16⟩, ⟨120,16⟩, ⟨121,16⟩, ⟨122,16⟩]

def charge (i : Axis) := Meter.lookup #[
  0,0,0,0,0,0,101743875,123565061,293095756,92204028,113946106,283808353,189807602,216707824,433657829,176605688,203462268,420557691,307116497,340864832,608094449,290484815,324208518,591507247,455121297,502493101,846318031,430611485,477949201,821918192,654531563,716356386,1116501173,631249047,692692921,1094944749,842802629,875316885,1095317128,802924128,835424663,1055516925,539607861,564187652,686563740,498987008,523593838,645998544,184333646,207396119,315624820,183730759,206755008,315235057] i

def sample := selected NextRows.table hints

theorem accepted : checks box 65 sample charge = true := by native_decide

theorem valid (j : ℕ) (_ : j < 65+1) : (sample j).valid :=
  selected_valid NextRows.valid hints j

end Rates13429

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
