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

namespace Rates13406

def box : PatchBox := ⟨2052/1000000,4104/1000000,5000/1000000,5108/1000000⟩

def hints : Array SliceIndex := #[
  ⟨45,16⟩, ⟨46,16⟩, ⟨47,16⟩, ⟨48,16⟩, ⟨49,16⟩, ⟨50,16⟩, ⟨51,16⟩, ⟨52,16⟩, ⟨53,15⟩, ⟨54,15⟩, ⟨55,15⟩, ⟨56,15⟩, ⟨57,15⟩, ⟨58,15⟩, ⟨59,15⟩, ⟨60,15⟩, ⟨61,15⟩, ⟨62,15⟩, ⟨63,15⟩, ⟨64,15⟩, ⟨65,15⟩, ⟨66,15⟩, ⟨67,15⟩, ⟨68,15⟩, ⟨69,15⟩, ⟨70,15⟩, ⟨71,15⟩, ⟨72,15⟩, ⟨73,15⟩, ⟨74,15⟩, ⟨75,15⟩, ⟨76,15⟩, ⟨77,15⟩, ⟨78,15⟩, ⟨79,15⟩, ⟨79,16⟩, ⟨80,16⟩, ⟨81,16⟩, ⟨82,16⟩, ⟨83,16⟩, ⟨84,16⟩, ⟨85,15⟩, ⟨86,15⟩, ⟨87,15⟩, ⟨88,15⟩, ⟨89,15⟩, ⟨90,15⟩, ⟨91,15⟩, ⟨92,15⟩, ⟨93,15⟩, ⟨94,15⟩, ⟨95,15⟩, ⟨96,15⟩, ⟨97,15⟩, ⟨98,15⟩, ⟨99,15⟩, ⟨100,15⟩, ⟨101,15⟩, ⟨102,15⟩, ⟨103,15⟩, ⟨104,15⟩, ⟨105,15⟩, ⟨106,15⟩, ⟨107,15⟩, ⟨107,16⟩, ⟨108,16⟩]

def charge (i : Axis) := Meter.lookup #[
  0,0,0,0,0,0,100006527,121720914,291839071,94049366,115715238,286040736,187452221,214295561,431742013,179234916,206051712,423588538,304153559,337841622,605559128,293825728,327498955,595259119,450738866,497933914,842350839,435529423,482703810,827210561,650142247,711328286,1113866460,635673488,696623619,1100483014,835895514,868180793,1088421188,811210349,843487445,1063784944,532082842,556471350,678850339,506717763,531122988,653519603,183735512,206527952,315733731,183370616,206142799,315502871] i

def sample := selected NextRows.table hints

theorem accepted : checks box 65 sample charge = true := by native_decide

theorem valid (j : ℕ) (_ : j < 65+1) : (sample j).valid :=
  selected_valid NextRows.valid hints j

end Rates13406

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
