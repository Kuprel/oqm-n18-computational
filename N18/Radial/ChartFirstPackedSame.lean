import N18.Radial.ChartFirstPackedGroup
import N18.Radial.ChartFastEdgeGroup

namespace N18.Radial.Fast.PackedCost

open N18.Interpolation.LabelLaw.Ball.Chart

theorem group_eq (s l q c : ℕ) (top : Bool) (G : Batch.Engine) (B : Series.Block)
    (ps : List Test) :
    group s l q c top G B ps = edgeGroup s l q c top G B ps := by
  let I := fixedInput G B s
  have e : ∀ i, (I.sweeps.get i).source = (I.sweeps.get 0).source := by
    intro i
    simp only [I,fixedInput,quick_ok,gathered,cache_ok]
  simp only [group,edgeGroup,check_eq,Limb.score_eq _ (fixedInput G B s) _ _ _ _ _ _ e,
    edgeScore_eq _ (fixedInput G B s) _ _ _ _ _ _ e]

end N18.Radial.Fast.PackedCost
