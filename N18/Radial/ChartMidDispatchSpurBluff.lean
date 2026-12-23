import N18.Radial.ChartMidDispatchSpurSolve
import N18.Radial.ChartMidDispatchScaleCanyonProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Bluff
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel part n piece den : ℕ}

open Bookends (market)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Canyon (Recipe)

def propose (z : Recipe) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (F : Fast.Refine.Latitude.Forest.Trees L.rows)
    (coarse : Fast.Sheet 1) (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market × Fast.Market) (b : Chart.Latitude.Cover.Pair) (prior : Option Fast.Refine.Latitude.Scale.Pilot) (X : Base.Data L) :=
  let H := Peak.table g b.1
  let q := Fast.Refine.Latitude.Streaming.combine
    (Fast.Refine.Latitude.Streaming.starter coarse R M.1)
    (Fast.Refine.Latitude.Streaming.starter coarse R M.2)
  let Z : Fast.Refine.Test L.rows L.cols := ⟨D,X,Base.vertical L,Fast.Word.zero,false,depth⟩
  let A := Fast.Refine.Latitude.Reach.collect z.rules (Fast.PriceRows.table q) T F Z H
  Fast.Refine.Latitude.Spur.solve q R M.1 M.2 A fuel z.cut z.extra prior



variable {z : Recipe}

def test (z : Recipe) (L : Layout) (B : Chart.Series.Block) (depth fuel n den : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let g := propose z L D T F (Fast.Refine.Latitude.Streaming.rough T F) (Canyon.slopes B) (allowance D) depth fuel
  let f := fun M (b _t : Chart.Latitude.Cover.Pair) X Y =>
    decide (b.1 ≤ 60000 ∧ b.2 ≤ 60000) &&
    Fast.Refine.Latitude.Scale.series (fun prior k => g M b prior (Turn.chord k den X Y)) none (List.range den)
  Turn.Ribbons.partition n D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts market f


def trellised (z : Recipe) (B : Chart.Series.Block) (s w depth fuel n den : ℕ) :=
  decide (0 < s ∧ 0 < n ∧ 0 < den) && B.valid && Fixed.Series.limits B &&
    test z (First.Anisotropic.grid s w) B depth fuel n den

theorem trellised_eq :
    trellised z B s w depth fuel n den = Canyon.trellised z B s w depth fuel n den := by
  simp only [trellised,Canyon.trellised,test,Canyon.test,propose,Canyon.propose,
    Fast.Refine.Latitude.Spur.solve_eq]

theorem lift (pass : trellised z B s w depth fuel n den = true) :
    Area.Done B.t₀ B.t₁ B.c₀ B.c₁ := by
  rw [trellised_eq] at pass
  exact Canyon.lift pass

end Chart.First.Inland.Bluff
end
end N18.Interpolation.LabelLaw.Ball
