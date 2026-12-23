import N18.Radial.ChartCheckedMiddle
import N18.Radial.ChartSeriesPrices

namespace N18.Radial.Fast
open N18.Interpolation.LabelLaw.Ball.Chart Series Batch

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem outerLast_0_complete : Complete 0 100000 false outerEngine outerLast_0 :=
  complete 9950 0 100000 false outerEngine outerLast_0 (by decide +kernel) (by decide)
  (ForBiases.cons _ _ _ _ _ _ outerLast0C60000
  (ForBiases.cons _ _ _ _ _ _ outerLast0C62000
  (ForBiases.cons _ _ _ _ _ _ outerLast0C64000
  (ForBiases.cons _ _ _ _ _ _ outerLast0C66000
  (ForBiases.cons _ _ _ _ _ _ outerLast0C68000
  (ForBiases.cons _ _ _ _ _ _ outerLast0C70000
  (ForBiases.empty _ _ _ _ _ _)))))))

theorem outerLast_1_complete : Complete 0 100000 false outerEngine outerLast_1 :=
  complete 11600 0 100000 false outerEngine outerLast_1 (by decide +kernel) (by decide)
  (ForBiases.cons _ _ _ _ _ _ outerLast1C60000
  (ForBiases.cons _ _ _ _ _ _ outerLast1C62500
  (ForBiases.cons _ _ _ _ _ _ outerLast1C65000
  (ForBiases.cons _ _ _ _ _ _ outerLast1C67500
  (ForBiases.cons _ _ _ _ _ _ outerLast1C70000
  (ForBiases.empty _ _ _ _ _ _))))))

theorem outerLast_2_complete : Complete 0 100000 false outerEngine outerLast_2 :=
  complete 11150 0 100000 false outerEngine outerLast_2 (by decide +kernel) (by decide)
  (ForBiases.cons _ _ _ _ _ _ outerLast2C60000
  (ForBiases.cons _ _ _ _ _ _ outerLast2C62000
  (ForBiases.cons _ _ _ _ _ _ outerLast2C64000
  (ForBiases.cons _ _ _ _ _ _ outerLast2C66000
  (ForBiases.cons _ _ _ _ _ _ outerLast2C68000
  (ForBiases.cons _ _ _ _ _ _ outerLast2C70000
  (ForBiases.empty _ _ _ _ _ _)))))))

theorem outerLast_complete : outerEngine.Lower outerLast 100000 := by
  apply fullyLower
  intro B h
  change B ∈ [outerLast_0,outerLast_1,outerLast_2] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact outerLast_0_complete
  · exact outerLast_1_complete
  · exact outerLast_2_complete

end N18.Radial.Fast
