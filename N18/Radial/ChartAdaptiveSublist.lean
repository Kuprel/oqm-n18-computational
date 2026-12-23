import N18.Radial.ChartAdaptiveResult

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive
open Batch Chart.Series


theorem sublist {s l q c : ℕ} {top : Bool} {G : Engine} {B : Block} {xs ys : List ℕ}
    (h : Fast.ForTilts s l q c top G B xs)
    (h' : ys.all (fun y => xs.contains y) = true) :
    Fast.ForTilts s l q c top G B ys := by
  intro y hy
  exact h y (List.contains_iff_mem.mp (List.all_eq_true.mp h' y hy))

theorem member {G : Engine} {l q : ℕ} {top : Bool} {B : Block} {ws : List Patch}
    (hp : ∀ w ∈ ws, Priced G l q top B w)
    {u : Cell} 
    (ha : ws.any (fun w => w.has u.bias u.tilt) = true) :
    ∃ s, 0 < s ∧ ∀ j : Box.Pair,
      Fast.condition s l q (Fixed.Series.endpoint u.bias j.1) (Fixed.Series.endpoint u.tilt j.2)
        top G B := by
  obtain ⟨w,hw,hc⟩ := List.any_eq_true.mp ha
  obtain ⟨hs,b₀,b₁,t₀,t₁⟩ := of_decide_eq_true hc
  refine ⟨w.step,hs,?_⟩
  rintro ⟨i,j⟩
  exact hp w hw _ (by cases i <;> assumption) _ (by cases j <;> assumption)

end Chart.Adaptive
end
end N18.Interpolation.LabelLaw.Ball
