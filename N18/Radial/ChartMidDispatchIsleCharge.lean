import N18.Radial.ChartMidDispatchIsleSpec
import N18.Radial.ChartMidDispatchIsleDominance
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
open Fast.Refine.Latitude.Isle


set_option maxHeartbeats 165000
set_option maxRecDepth 8192

theorem chargeIsle (q : Spec L.rows L.cols) (hp : Pays pay) (depth : ℕ)
    (eX : X = q.result)
    (h : Base.Lower L (Base.read L X) F) (hi : Integrable (realize F) tableLaw)
    (g : Ground L a F) (ha : ∀ i, 0 ≤ a i) (e : ∀ i, (H.get i).interval.Holds (a i))
    (E : Set Table) :
    Step (Book.empty n) (account q (Base.prepare L X 0 false depth) H pay)
      (selected L E) (∫ x in E, realize F x ∂tableLaw) := by
  subst X
  let p := plane L (Base.read L q.result)
  let Z := Base.prepare L q.result 0 false depth
  let W := Base.prepare L (Turn.chord 0 1 q.left q.right) 0 false depth
  let A := Base.prepare L q.left 0 false depth
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) Z.board
  let f := lot q.choice T A q.right H
  have b := Base.walk_ok L
    (fun B v => Fast.Refine.Latitude.Isle.post q.tariff q.size q.tick q.count pay B (f v))
    (Book.empty n)
    (fun v => (p v).moments (L.grid.tile v) v.1 E)
    (fun v => ∫ x in E, localBest L (Base.read L q.result) a v x ∂tableLaw) (by
      intro B v
      have hW := Base.spacing_ok L q.result 0 false depth v

      rw [Fast.Refine.Latitude.Isle.post]
      split
      · apply Chart.Latitude.local_split _ hp _ hW (guarantee_ok v hW (ha _) (e _)) v.1 _ B E
        rw [show Fast.Refine.Latitude.Border.shared (f v).x (f v).y =
          Fast.Refine.Latitude.LocalSplit.site T W v from
            (Fast.Refine.Latitude.Isle.wide (f v).x (f v).y).trans (sampled q.left q.right T v.2.1.1 v.2.1.2 v.2.2 v.1 0 1)]
        have boards : Z.board = W.board := by
          simp only [Z,W,Base.prepare]
          rfl
        unfold T
        rw [boards,site_eq W v rfl]
        exact coarse_ok q.left q.right q.tick q.count depth v q.small
      · apply Chart.Latitude.local_split _ hp _ hW (guarantee_ok v hW (ha _) (e _)) v.1 _ B E
        rw [show Fast.Refine.Latitude.Isle.pick q.tick q.count (f v).x (f v).y =
          Fast.Refine.Latitude.LocalSplit.site T Z v from
            sampled q.left q.right T v.2.1.1 v.2.1.2 v.2.2 v.1 q.tick q.count]
        unfold T
        rw [site_eq Z v rfl]
        exact quad_ok L q.result depth v)
  rw [sum_moments] at b
  exact b.mono (revenue h g ha hi E)

end Chart.First.Basal
end
end N18.Interpolation.LabelLaw.Ball
