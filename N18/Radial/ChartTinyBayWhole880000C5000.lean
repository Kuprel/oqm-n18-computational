import N18.Radial.ChartTinyBayRiver880000C5000
import N18.Radial.ChartTinyBayStrip913000

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace BayWhole880000C5000
open Latitude.Dawn

theorem done : Done 830000 880000 5000 60000 := by
  refine across BayRiver880000C5000.done ?_
  intro p t E hp hq ht hx hy he
  have h : rad 880000 < rad 913000 := by norm_num [rad]
  have k := hx.1.2.trans_lt h
  exact BayStrip913000.done hp hq ht ⟨⟨hx.1.1,k.le⟩,Or.inl k⟩ hy he

theorem area : First.Inland.Area.Done 830000 880000 5000 60000 := by
  intro p t E hp hq ht hx hy he
  exact done hp hq.2 ht hx hy he

end BayWhole880000C5000

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
