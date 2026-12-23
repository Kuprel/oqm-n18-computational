import N18.Radial.ChartFirstInlandGround
import N18.Radial.ChartFirstInlandPanel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland
open Mesh North Chart.Lattice Fast.Refine Chart.Latitude.Cover


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def slopes (B : Chart.Series.Block) := innerSlopes (B.c₀,B.c₁) (B.t₀,B.t₁) B.polar

def quote (x : Pair) := Fast.formMarket (Tiny.sparse (innerRates x.1 x.2))

def test (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let f := process L D (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.quick D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f

theorem extract {L : Layout} (h : test L B depth fuel = true) (e : Chart.Series.Range u B) :
    ∃ n : ℕ, ∃ v : Fast.Sheet (n+1),
      Fast.Refine.Latitude.runs (r:=L.rows) (c:=L.cols) (Fast.PriceRows.Layout.board L)
        (Base.vertical L) (sheet L B u) (Chart.Latitude.Cover.table (slopes B) u.bias.1)
        depth v (allowance (Fast.PriceRows.Layout.board L)) (quote u.bias) = true := by
  let D := Fast.PriceRows.Layout.board L
  let f := process L D (slopes B) (allowance D) depth fuel
  simp only [test,Fast.FixedRows.board_eq,Fast.FixedAngle.board_eq,
    Fast.Refine.Panel.quick_eq] at h
  have j := batch_ok L B B.c₀ B.cs B.t₀ B.ts quote f e.2.1 e.2.2.1 h
  rcases u with ⟨φ,b,t⟩
  have he : φ = B.polar := e.1
  subst φ
  exact Fast.Refine.Latitude.Solve.passed (r:=L.rows) (c:=L.cols) j

end Chart.First.Inland
end
end N18.Interpolation.LabelLaw.Ball
