import N18.Radial.ChartLatitudeFluxDeltaRows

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

namespace Rates13398

def box : PatchBox := ⟨0/1000000,2052/1000000,5325/1000000,5433/1000000⟩

def hints : Array SliceIndex := #[
  ⟨0,16⟩, ⟨1,16⟩, ⟨2,16⟩, ⟨3,16⟩, ⟨4,16⟩, ⟨5,16⟩, ⟨6,16⟩, ⟨7,16⟩, ⟨8,16⟩, ⟨9,16⟩, ⟨10,16⟩, ⟨11,16⟩, ⟨12,16⟩, ⟨14,15⟩, ⟨15,15⟩, ⟨16,15⟩, ⟨17,15⟩, ⟨18,15⟩, ⟨19,15⟩, ⟨20,15⟩, ⟨21,15⟩, ⟨22,15⟩, ⟨23,15⟩, ⟨24,15⟩, ⟨25,15⟩, ⟨26,15⟩, ⟨27,15⟩, ⟨28,15⟩, ⟨29,15⟩, ⟨30,15⟩, ⟨31,16⟩, ⟨32,16⟩, ⟨33,16⟩, ⟨34,16⟩, ⟨36,15⟩, ⟨37,15⟩, ⟨38,15⟩, ⟨39,15⟩, ⟨40,15⟩, ⟨41,15⟩, ⟨42,15⟩, ⟨43,15⟩, ⟨44,15⟩, ⟨45,15⟩, ⟨46,15⟩, ⟨47,15⟩, ⟨48,15⟩, ⟨49,15⟩, ⟨50,15⟩, ⟨51,15⟩, ⟨52,15⟩, ⟨53,15⟩, ⟨54,16⟩, ⟨55,16⟩, ⟨56,16⟩, ⟨57,16⟩, ⟨58,16⟩, ⟨59,16⟩, ⟨60,16⟩, ⟨61,16⟩, ⟨62,16⟩, ⟨63,16⟩, ⟨64,16⟩, ⟨65,16⟩, ⟨66,16⟩, ⟨67,16⟩]

def charge (i : Axis) := Meter.lookup #[
  0,0,0,0,0,0,97981762,119727150,289222527,96015907,117746894,287304998,184615769,211483134,427927200,181901834,208761018,425232765,300560470,334347003,600829698,297146040,330927893,597423792,445427808,493011769,836162534,440395826,487973646,831151598,644469735,706288229,1108764112,639689875,701440505,1104316178,826405823,859334453,1079163610,818251884,851178088,1071024877,524709796,549766244,672234108,516305900,541367758,663841342,183949817,207288207,317014312,183833414,207165342,316938486] i

def sample := selected DeltaRows.table hints

theorem accepted : checks box 65 sample charge = true := by native_decide

theorem valid (j : ℕ) (_ : j < 65+1) : (sample j).valid :=
  selected_valid DeltaRows.valid hints j

end Rates13398

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
