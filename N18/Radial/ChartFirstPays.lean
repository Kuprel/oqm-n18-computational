import N18.Radial.ChartFirstByRule
import N18.Radial.ChartFirstScan

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine


namespace Rules
open Pool


variable {n : ℕ}

/-- The only contract on a choice rule concerns the exact charge booked.
It makes no assumption about the quality or range of any estimated price. -/
def Pays (pay : ByRule.Rule n) :=
  ∀ (B : Book n) (w : Fast.Weights) (m : ℤ) (H : Axis → ℝ) (y : ℝ),
    Encloses w H → y ∈ Icc 0 (mass w.weight) →
      Step B (pay B w m) (fun i => y * H i) (y * Fixed.real m)

theorem pick_good (i j : Fin n) (x y : UInt64) (m w : ℤ) (hw : 0 ≤ w) :
    (Quick.pick i j x y m w).see.good w :=
  ⟨le_max_left _ _,max_le hw (min_le_right _ _)⟩

theorem search_good (P : Quick.Guide n) (i j : Fin 22) (a b : Quick.SixWords)
    (m w : ℤ) (target : UInt64) (fuel : ℕ) (low high : Fin n) (x y : UInt64)
    (hw : 0 ≤ w) : (Quick.search P i j a b m w target fuel low high x y).see.good w := by
  induction fuel generalizing low high x y with
  | zero => exact pick_good _ _ _ _ _ _ hw
  | succ fuel ih =>
    rw [Quick.search]
    split
    · exact pick_good _ _ _ _ _ _ hw
    · dsimp only
      split <;> apply ih

theorem offer_good (P : Quick.Guide (n+1)) (u : Fast.Weights) (m : ℤ)
    (hw : 0 ≤ u.weight) : (Quick.offer P u m).see.good u.weight := by
  unfold Quick.offer
  split
  · exact ⟨hw,le_rfl⟩
  · dsimp only
    split
    · exact ⟨hw,le_rfl⟩
    · split
      · exact ⟨hw,le_rfl⟩
      · exact search_good _ _ _ _ _ _ _ _ _ _ _ _ _ hw

theorem quick_pays (P : Quick.Guide (n+1)) : Pays (Quick.assign P) := by
  intro B w m H y h hy
  rw [Quick.assign,dense_push]
  exact Step.push B m h (offer_good P w m h.pos.le) hy

end Rules

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
