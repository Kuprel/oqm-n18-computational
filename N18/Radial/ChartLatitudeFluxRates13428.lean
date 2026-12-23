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

namespace Rates13428

def box : PatchBox := ⟨4104/1000000,6156/1000000,5000/1000000,5108/1000000⟩

def hints : Array SliceIndex := #[
  ⟨58,16⟩, ⟨59,16⟩, ⟨60,16⟩, ⟨61,16⟩, ⟨62,16⟩, ⟨63,16⟩, ⟨64,16⟩, ⟨65,16⟩, ⟨66,16⟩, ⟨67,16⟩, ⟨68,15⟩, ⟨69,15⟩, ⟨70,15⟩, ⟨71,15⟩, ⟨72,15⟩, ⟨73,15⟩, ⟨74,15⟩, ⟨75,15⟩, ⟨76,15⟩, ⟨77,15⟩, ⟨78,15⟩, ⟨79,15⟩, ⟨80,15⟩, ⟨81,15⟩, ⟨82,15⟩, ⟨83,15⟩, ⟨84,15⟩, ⟨85,15⟩, ⟨86,15⟩, ⟨87,15⟩, ⟨88,15⟩, ⟨89,15⟩, ⟨90,15⟩, ⟨91,15⟩, ⟨92,15⟩, ⟨93,15⟩, ⟨94,15⟩, ⟨94,16⟩, ⟨95,16⟩, ⟨96,16⟩, ⟨97,16⟩, ⟨98,16⟩, ⟨99,16⟩, ⟨100,16⟩, ⟨101,16⟩, ⟨102,15⟩, ⟨103,15⟩, ⟨104,15⟩, ⟨105,15⟩, ⟨106,15⟩, ⟨107,15⟩, ⟨108,15⟩, ⟨109,15⟩, ⟨110,15⟩, ⟨111,15⟩, ⟨112,15⟩, ⟨113,15⟩, ⟨114,15⟩, ⟨115,15⟩, ⟨116,15⟩, ⟨117,15⟩, ⟨118,15⟩, ⟨119,15⟩, ⟨120,15⟩, ⟨121,15⟩, ⟨121,16⟩]

def charge (i : Axis) := Meter.lookup #[
  0,0,0,0,0,0,101752695,123547943,293348665,92180357,113896745,284028388,189839995,216724024,434034515,176596862,203437588,420892894,307165601,340876509,608529567,290488842,324175426,591897135,455195330,502430265,846704252,430626098,477827241,822244816,654745561,716293748,1116855246,631412609,692577169,1095242504,843215261,875513492,1095668087,803225733,835510191,1055756175,539250792,563614504,685967260,498533514,522923644,645304350,184173084,207046449,315259088,183565220,206401150,314865447] i

def sample := selected NextRows.table hints

theorem accepted : checks box 65 sample charge = true := by native_decide

theorem valid (j : ℕ) (_ : j < 65+1) : (sample j).valid :=
  selected_valid NextRows.valid hints j

end Rates13428

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
