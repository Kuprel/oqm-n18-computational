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

namespace Rates13361

def box : PatchBox := ⟨513/1000000,1026/1000000,5000/1000000,5054/1000000⟩

def hints : Array SliceIndex := #[
  ⟨6,5⟩, ⟨7,5⟩, ⟨8,5⟩, ⟨9,5⟩, ⟨9,6⟩, ⟨10,6⟩, ⟨11,6⟩, ⟨12,6⟩, ⟨13,6⟩, ⟨14,6⟩, ⟨15,6⟩, ⟨16,6⟩, ⟨17,6⟩, ⟨18,6⟩, ⟨19,6⟩, ⟨20,6⟩, ⟨21,6⟩, ⟨22,6⟩, ⟨23,6⟩, ⟨24,5⟩, ⟨25,5⟩, ⟨26,5⟩, ⟨27,5⟩, ⟨28,5⟩, ⟨29,5⟩, ⟨30,5⟩, ⟨31,5⟩, ⟨32,5⟩, ⟨33,5⟩, ⟨34,5⟩, ⟨35,5⟩, ⟨36,5⟩, ⟨37,5⟩, ⟨38,5⟩, ⟨39,5⟩, ⟨40,5⟩, ⟨41,5⟩, ⟨42,5⟩, ⟨43,5⟩, ⟨44,5⟩, ⟨45,5⟩, ⟨45,6⟩, ⟨46,6⟩, ⟨47,6⟩, ⟨48,6⟩, ⟨49,6⟩, ⟨50,6⟩, ⟨51,6⟩, ⟨52,6⟩, ⟨53,6⟩, ⟨54,6⟩, ⟨55,6⟩, ⟨56,6⟩, ⟨57,6⟩, ⟨58,5⟩, ⟨59,5⟩, ⟨60,5⟩, ⟨61,5⟩, ⟨62,5⟩, ⟨63,5⟩, ⟨64,5⟩, ⟨65,5⟩, ⟨66,5⟩, ⟨67,5⟩, ⟨68,5⟩, ⟨69,5⟩]

def charge (i : Axis) := Meter.lookup #[
  0,0,0,0,0,0,97031728,118677959,289056139,95530225,117173578,287565264,183376054,210187365,427742840,181299256,208108786,425670323,299036404,332706577,600475418,296425914,330095078,597866797,443194700,490340867,834890054,439352887,486498070,831052871,642738624,703622181,1107774632,639142761,700010997,1104251300,823643770,855919193,1076228438,817414902,849689771,1070002844,519398965,543699015,666086981,512967884,537269034,659658167,183192841,205789785,315548542,183113740,205709290,315478577] i

def sample := selected DeltaRows.table hints

theorem accepted : checks box 65 sample charge = true := by native_decide

theorem valid (j : ℕ) (_ : j < 65+1) : (sample j).valid :=
  selected_valid DeltaRows.valid hints j

end Rates13361

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
