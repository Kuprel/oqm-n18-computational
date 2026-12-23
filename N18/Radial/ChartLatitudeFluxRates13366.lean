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

namespace Rates13366

def box : PatchBox := ⟨1026/1000000,2052/1000000,5000/1000000,5054/1000000⟩

def hints : Array SliceIndex := #[
  ⟨9,9⟩, ⟨10,9⟩, ⟨11,9⟩, ⟨12,9⟩, ⟨13,9⟩, ⟨14,9⟩, ⟨15,8⟩, ⟨16,8⟩, ⟨17,8⟩, ⟨18,8⟩, ⟨19,8⟩, ⟨20,8⟩, ⟨21,8⟩, ⟨22,8⟩, ⟨23,8⟩, ⟨23,9⟩, ⟨24,9⟩, ⟨25,9⟩, ⟨26,9⟩, ⟨27,9⟩, ⟨28,9⟩, ⟨29,9⟩, ⟨30,9⟩, ⟨31,9⟩, ⟨32,9⟩, ⟨33,9⟩, ⟨34,9⟩, ⟨35,9⟩, ⟨36,9⟩, ⟨37,9⟩, ⟨38,9⟩, ⟨39,9⟩, ⟨40,9⟩, ⟨41,9⟩, ⟨42,9⟩, ⟨43,8⟩, ⟨44,8⟩, ⟨45,8⟩, ⟨46,8⟩, ⟨47,8⟩, ⟨48,8⟩, ⟨49,8⟩, ⟨50,8⟩, ⟨51,8⟩, ⟨52,8⟩, ⟨53,8⟩, ⟨54,8⟩, ⟨55,8⟩, ⟨56,8⟩, ⟨56,9⟩, ⟨57,9⟩, ⟨58,9⟩, ⟨59,9⟩, ⟨60,9⟩, ⟨61,9⟩, ⟨62,9⟩, ⟨63,9⟩, ⟨64,9⟩, ⟨65,9⟩, ⟨66,9⟩, ⟨67,9⟩, ⟨68,9⟩, ⟨69,9⟩, ⟨70,9⟩, ⟨71,9⟩, ⟨72,9⟩]

def charge (i : Axis) := Meter.lookup #[
  0,0,0,0,0,0,98034570,119693768,290019368,95034716,116680582,287063024,184754677,211572567,429105551,180610429,207421081,424978790,300767109,334440953,602199190,295558694,329228486,596998397,445743983,492896372,837422088,438077093,485223709,829774146,645191201,706133608,1109956434,637969426,698847681,1103031968,827777467,860054902,1080349933,815344107,847619321,1067929975,523654129,547950050,670333665,510833915,535134365,657522758,183320003,205944542,315598625,183152147,205771082,315467897] i

def sample := selected DeltaRows.table hints

theorem accepted : checks box 65 sample charge = true := by native_decide

theorem valid (j : ℕ) (_ : j < 65+1) : (sample j).valid :=
  selected_valid DeltaRows.valid hints j

end Rates13366

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
