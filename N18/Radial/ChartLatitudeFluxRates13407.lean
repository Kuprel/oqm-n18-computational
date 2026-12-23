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

namespace Rates13407

def box : PatchBox := ⟨2052/1000000,4104/1000000,5108/1000000,5216/1000000⟩

def hints : Array SliceIndex := #[
  ⟨44,16⟩, ⟨45,16⟩, ⟨46,16⟩, ⟨47,16⟩, ⟨48,16⟩, ⟨49,16⟩, ⟨50,16⟩, ⟨51,16⟩, ⟨52,16⟩, ⟨53,16⟩, ⟨54,16⟩, ⟨55,16⟩, ⟨56,16⟩, ⟨57,16⟩, ⟨58,16⟩, ⟨59,16⟩, ⟨60,16⟩, ⟨61,16⟩, ⟨62,16⟩, ⟨63,16⟩, ⟨64,16⟩, ⟨65,16⟩, ⟨66,16⟩, ⟨68,15⟩, ⟨69,15⟩, ⟨70,15⟩, ⟨71,15⟩, ⟨72,15⟩, ⟨73,15⟩, ⟨74,15⟩, ⟨75,15⟩, ⟨76,15⟩, ⟨77,15⟩, ⟨78,15⟩, ⟨79,15⟩, ⟨80,15⟩, ⟨81,15⟩, ⟨82,15⟩, ⟨82,16⟩, ⟨83,16⟩, ⟨84,16⟩, ⟨85,16⟩, ⟨86,16⟩, ⟨87,16⟩, ⟨88,16⟩, ⟨89,16⟩, ⟨90,16⟩, ⟨91,16⟩, ⟨92,16⟩, ⟨93,16⟩, ⟨94,16⟩, ⟨95,16⟩, ⟨96,16⟩, ⟨97,16⟩, ⟨98,16⟩, ⟨99,16⟩, ⟨100,16⟩, ⟨101,16⟩, ⟨102,16⟩, ⟨103,16⟩, ⟨104,16⟩, ⟨105,16⟩, ⟨106,16⟩, ⟨107,16⟩, ⟨108,16⟩, ⟨109,16⟩]

def charge (i : Axis) := Meter.lookup #[
  0,0,0,0,0,0,100004024,121746130,291587263,94094201,115787348,285837361,187428173,214288429,431371646,179272209,206105530,423280039,304114775,337840589,605133470,293858193,327568854,594904971,450679593,498012299,841977111,435570087,482881752,826937255,649949455,711423026,1113501265,635572334,696810899,1100218807,835513970,868015684,1088100231,810993834,843487325,1063629708,532450915,557055501,679457820,507265804,531887579,654308041,183907303,206895877,316095166,183544733,206512138,315867302] i

def sample := selected NextRows.table hints

theorem accepted : checks box 65 sample charge = true := by native_decide

theorem valid (j : ℕ) (_ : j < 65+1) : (sample j).valid :=
  selected_valid NextRows.valid hints j

end Rates13407

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
