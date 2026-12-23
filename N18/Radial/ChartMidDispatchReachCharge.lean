import N18.Radial.ChartMidDispatchReachLedger
import N18.Radial.ChartLatitudeAligned

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Basal
open Mesh Chart.Lattice Finset Bank Pay Fast.Refine

open First.Rules Chart.North

variable {n : ℕ} {pay : ByRule.Rule n} {L : Layout} {F : Field} {a : Fin 13 → ℝ}
    {H : Fast.Cache 13 Fast.Word} {X : Base.Data L}

open Fast.Refine.Latitude.LocalSplit (site_eq)
open Fast.Refine.Latitude.Reach

theorem chargeReach (R : Rules) (hp : Pays pay) (depth : ℕ)
    (h : Base.Lower L (Base.read L X) F) (hi : Integrable (realize F) tableLaw)
    (g : Ground L a F) (ha : ∀ i, 0 ≤ a i) (e : ∀ i, (H.get i).interval.Holds (a i))
    (E : Set Table) :
    Step (Book.empty n) (account R (Base.prepare L X 0 false depth) H pay)
      (selected L E) (∫ x in E, realize F x ∂tableLaw) := by
  let p := plane L (Base.read L X)
  let Z := Base.prepare L X 0 false depth
  have b := Base.walk_ok L (enter R (Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) Z.board) Z H pay) (Book.empty n)
    (fun v => (p v).moments (L.grid.tile v) v.1 E)
    (fun v => ∫ x in E, localBest L (Base.read L X) a v x ∂tableLaw) (by
      intro B v
      have hW := Base.spacing_ok L X 0 false depth v
      have hQ := quad_ok L X depth v
      rw [enter]
      apply Chart.Latitude.local_split _ hp _ hW (guarantee_ok v hW (ha _) (e _)) v.1 _ B E
      rw [site_eq Z v rfl]
      exact hQ)
  rw [sum_moments] at b
  exact b.mono (revenue h g ha hi E)

end Chart.First.Basal
end
end N18.Interpolation.LabelLaw.Ball
