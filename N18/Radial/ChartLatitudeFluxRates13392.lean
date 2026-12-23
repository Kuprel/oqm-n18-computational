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

namespace Rates13392

def box : PatchBox := ⟨0/1000000,2052/1000000,5216/1000000,5325/1000000⟩

def hints : Array SliceIndex := #[
  ⟨1,15⟩, ⟨2,15⟩, ⟨3,15⟩, ⟨4,15⟩, ⟨5,15⟩, ⟨6,15⟩, ⟨7,15⟩, ⟨8,15⟩, ⟨9,15⟩, ⟨10,15⟩, ⟨11,15⟩, ⟨12,15⟩, ⟨13,15⟩, ⟨14,15⟩, ⟨15,15⟩, ⟨16,15⟩, ⟨17,15⟩, ⟨18,15⟩, ⟨19,15⟩, ⟨20,15⟩, ⟨21,15⟩, ⟨22,15⟩, ⟨23,16⟩, ⟨24,16⟩, ⟨25,16⟩, ⟨26,16⟩, ⟨27,16⟩, ⟨28,16⟩, ⟨29,16⟩, ⟨30,16⟩, ⟨31,16⟩, ⟨32,16⟩, ⟨33,16⟩, ⟨34,16⟩, ⟨36,15⟩, ⟨37,15⟩, ⟨38,15⟩, ⟨39,15⟩, ⟨40,15⟩, ⟨41,15⟩, ⟨42,15⟩, ⟨43,15⟩, ⟨44,15⟩, ⟨45,15⟩, ⟨46,15⟩, ⟨47,15⟩, ⟨48,15⟩, ⟨49,15⟩, ⟨50,15⟩, ⟨51,15⟩, ⟨52,15⟩, ⟨53,15⟩, ⟨54,15⟩, ⟨55,15⟩, ⟨56,15⟩, ⟨57,15⟩, ⟨58,15⟩, ⟨59,15⟩, ⟨60,15⟩, ⟨61,15⟩, ⟨62,15⟩, ⟨63,15⟩, ⟨64,15⟩, ⟨65,15⟩, ⟨66,15⟩, ⟨67,15⟩]

def charge (i : Axis) := Meter.lookup #[
  0,0,0,0,0,0,97993790,119713533,289480129,96003554,117708176,287540292,184653322,211504683,428311853,181906918,208749839,425585734,300618052,334367062,601276675,297164285,330908530,597831757,445516836,492963307,836566289,440428222,487868291,831499619,644705831,706243485,1109130417,639868740,701333978,1104639154,826837974,859548343,1079532420,818589046,851296907,1071299240,524383104,549222487,671665998,515885892,540730817,663180172,183787279,206930797,316644384,183667845,206804237,316567693] i

def sample := selected DeltaRows.table hints

theorem accepted : checks box 65 sample charge = true := by native_decide

theorem valid (j : ℕ) (_ : j < 65+1) : (sample j).valid :=
  selected_valid DeltaRows.valid hints j

end Rates13392

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
