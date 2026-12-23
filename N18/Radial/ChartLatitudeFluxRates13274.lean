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

namespace Rates13274

def box : PatchBox := ⟨0/1000000,513/1000000,5000/1000000,5054/1000000⟩

def hints : Array SliceIndex := #[
  ⟨2,6⟩, ⟨3,6⟩, ⟨4,6⟩, ⟨5,6⟩, ⟨6,6⟩, ⟨7,6⟩, ⟨8,6⟩, ⟨9,6⟩, ⟨10,6⟩, ⟨11,6⟩, ⟨12,6⟩, ⟨13,6⟩, ⟨14,5⟩, ⟨15,5⟩, ⟨16,5⟩, ⟨17,5⟩, ⟨18,5⟩, ⟨19,5⟩, ⟨20,5⟩, ⟨21,5⟩, ⟨22,5⟩, ⟨23,5⟩, ⟨24,5⟩, ⟨25,5⟩, ⟨26,5⟩, ⟨27,5⟩, ⟨28,5⟩, ⟨29,5⟩, ⟨30,5⟩, ⟨31,5⟩, ⟨32,5⟩, ⟨33,5⟩, ⟨34,5⟩, ⟨34,6⟩, ⟨35,6⟩, ⟨36,6⟩, ⟨37,6⟩, ⟨38,6⟩, ⟨39,6⟩, ⟨40,6⟩, ⟨41,6⟩, ⟨42,6⟩, ⟨43,6⟩, ⟨44,5⟩, ⟨45,5⟩, ⟨46,5⟩, ⟨47,5⟩, ⟨48,5⟩, ⟨49,5⟩, ⟨50,5⟩, ⟨51,5⟩, ⟨52,5⟩, ⟨53,5⟩, ⟨54,5⟩, ⟨55,5⟩, ⟨56,5⟩, ⟨57,5⟩, ⟨58,5⟩, ⟨59,5⟩, ⟨60,5⟩, ⟨61,5⟩, ⟨62,5⟩, ⟨62,6⟩, ⟨63,6⟩, ⟨64,6⟩, ⟨65,6⟩]

def charge (i : Axis) := Meter.lookup #[
  0,0,0,0,0,0,96533027,118176029,288567785,96027581,117669034,288067073,182687606,209497201,427058555,181989156,208797957,426361980,298171133,331840338,599611962,297293581,330962383,598735217,441920705,489065390,833620566,440629259,487773379,832331178,641533714,702402323,1106640382,640320892,701180973,1105460209,821576838,853851734,1074164693,819484043,851758709,1072073360,517271945,541573069,663962171,515107774,539409405,661799031,183154011,205747469,315545807,183127066,205719768,315522824] i

def sample := selected DeltaRows.table hints

theorem accepted : checks box 65 sample charge = true := by native_decide

theorem valid (j : ℕ) (_ : j < 65+1) : (sample j).valid :=
  selected_valid DeltaRows.valid hints j

end Rates13274

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
