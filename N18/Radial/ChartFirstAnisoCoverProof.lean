import N18.Radial.ChartFirstAnisoCover
import N18.Radial.ChartFirstEagerProof

namespace N18.Radial.Fast.Refine.Latitude.Eager

open N18.Interpolation.LabelLaw.Ball.Chart.First

variable {n : ℕ} {r : Fin 13 → ℕ} {k : ℕ} (pay : ByRule.Rule n)

theorem cover_eq (depth : ℕ) : cover pay depth = Latitude.cover pay depth := by
  induction depth with
  | zero => rfl
  | succ d ih =>
    funext W z q B
    simp only [cover,Latitude.cover,ih,eager_midline]
    cases q.cut false <;> rfl

theorem collect_eq (Z : Test r k) (H : Cache 13 Word) :
    collect pay Z H = Latitude.collect Z H pay := by
  have e : step pay Z H = Latitude.step Z H pay := by
    funext B x
    simp only [step,Latitude.step,cover_eq]
  simp only [collect,Latitude.collect,e]

end N18.Radial.Fast.Refine.Latitude.Eager
