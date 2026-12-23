import N18.Radial.ChartLatitudeRule
import N18.Radial.ChartFirstPays
import N18.Radial.ChartFirstAnisoNorth
import N18.Radial.ChartLatitudeCover

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine First First.Rules North Fast.Refine.Latitude

variable {n : ℕ} {pay : ByRule.Rule n} {L : Layout} {F : Field} {a : Fin 13 → ℝ} {H : Fast.Cache 13 Fast.Word}
    {X : Base.Data L}

theorem chargeRule (hp : Pays pay) (depth : ℕ)
    (h : Base.Lower L (Base.read L X) F) (hi : Integrable (realize F) tableLaw)
    (g : Ground L a F) (ha : ∀ i, 0 ≤ a i) (e : ∀ i, (H.get i).interval.Holds (a i))
    (E : Set Table) :
    Step (Book.empty n) (collect (Base.prepare L X 0 false depth) H pay)
      (selected L E) (∫ x in E, realize F x ∂tableLaw) := by
  let p := Base.plane L (Base.read L X) (rad 0)
  let Z := Base.prepare L X 0 false depth
  have b := Base.walk_ok L (Fast.Refine.Latitude.step Z H pay) (Book.empty n)
    (fun v => (p v).moments (L.grid.tile v) v.1 E)
    (fun v => ∫ x in E, localBest L (Base.read L X) a v x ∂tableLaw) (by
      intro B v
      have hW := Base.spacing_ok L X 0 false depth v
      have hQ := Base.quad_ok L X 0 false depth v
      rw [show rad 0 = 0 by norm_num [rad]] at hQ
      exact cut_ok hp hQ hW (guarantee_ok v hW (ha _) (e _)) v.1 depth B E)
  rw [Base.sum_moments] at b
  exact b.mono (revenue h g ha hi E)


end Chart.Latitude
end
end N18.Interpolation.LabelLaw.Ball
