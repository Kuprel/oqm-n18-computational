import N18.Radial.ChartLatitudeOrdered
import N18.Radial.ChartTinyArchHorizon

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Area
open Mesh Tiny.Arch


theorem extend_secured {a b : ℕ} {l u : ℚ} (low : Done 0 a 60000 70000)
    (high : Secured false (60/1000) (70/1000) l u)
    (left : (1000000:ℝ) - u ≤ a) (right : (b:ℝ) ≤ 1000000-l)
    (pole : (b:ℝ) ≤ 990000) : Done 0 b 60000 70000 := by
  intro p t E hp h ht r k he
  rcases lt_or_ge t (rad a) with e|e
  · exact low hp h ht ⟨r.1,e⟩ k he
  have hi := r.2
  unfold rad at hi e
  refine high hp h.2 ht ?_ ?_ ?_ he
  · unfold bias
    push_cast
    constructor <;> linarith only [h.1,h.2]
  · unfold depth
    exact ⟨by linarith only [right,hi],by linarith only [left,e]⟩
  constructor
  · intro z; cases z
  intro h'
  exfalso
  linarith only [pole,hi,h']

end Chart.Latitude.Area
end
end N18.Interpolation.LabelLaw.Ball
