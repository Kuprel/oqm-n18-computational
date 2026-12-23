import N18.Radial.ChartLatitudeGround

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def slopes (B : Chart.Series.Block) := rates (B.c₀,B.c₁) (B.t₀,B.t₁) B.polar

def quote (x : Pair) := Fast.formMarket (Tiny.sparse (outerRates x.1 x.2))

def process (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b _t : Pair) (X : Base.Data L) :=
  Fast.Refine.Latitude.Solve.run (r:=L.rows) (c:=L.cols) D (Base.vertical L) X
    (table g b.1) depth fuel R M

def test (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.PriceRows.Layout.board L
  let I := First.Anisotropic.input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let f := process L D (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.batch D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f

theorem extract {L : Layout} (h : test L B depth fuel = true) (e : Chart.Series.Range u B) :
    ∃ n : ℕ, ∃ v : Fast.Sheet (n+1),
      Fast.Refine.Latitude.runs (r:=L.rows) (c:=L.cols) (Fast.PriceRows.Layout.board L)
        (Base.vertical L) (First.Anisotropic.sheet L B u) (table (slopes B) u.bias.1)
        depth v (allowance (Fast.PriceRows.Layout.board L)) (quote u.bias) = true := by
  let D := Fast.PriceRows.Layout.board L
  let f := process L D (slopes B) (allowance D) depth fuel
  have j := First.Anisotropic.batch_ok L B B.c₀ B.cs B.t₀ B.ts quote f e.2.1 e.2.2.1 h
  rcases u with ⟨φ,b,t⟩
  have he : φ = B.polar := e.1
  subst φ
  exact Fast.Refine.Latitude.Solve.passed (r:=L.rows) (c:=L.cols) j

end Chart.Latitude.Cover
end
end N18.Interpolation.LabelLaw.Ball
