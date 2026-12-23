import N18.Radial.ChartLatitudeVolume1512
import N18.Radial.ChartLatitudeDawnUpperStrip
import N18.Radial.ChartLatitudeDawnFifthStrip
import N18.Radial.ChartFirstInlandStratum149

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn
open Mesh


theorem restrictDepth {a a' b i j : ℕ} (h : Done a b i j)
    (le : a ≤ a') : Done a' b i j := by
  intro p t E hp hq ht hx hy he
  have l : rad a ≤ rad a' := by
    unfold rad
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)
  exact h hp hq ht ⟨⟨l.trans hx.1.1,hx.1.2⟩,hx.2⟩ hy he

theorem edge1200 : Done 998800 1000000 0 100 :=
  across Volume1512.done tiny1200

theorem edge1105 : Done 998895 1000000 0 1000 :=
  across (restrictDepth edge1200 (by decide)) strip1105

theorem through1000 : Done 999000 1000000 0 60000 :=
  across (restrictDepth edge1105 (by decide)) First.Inland.Shallow.through149

end Chart.Latitude.Dawn
end
end N18.Interpolation.LabelLaw.Ball
