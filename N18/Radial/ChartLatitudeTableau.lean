import N18.Radial.ChartLatitudeRadical
import N18.Radial.ChartLatitudeSafeguard
import N18.Radial.ChartMidTableauProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def assigned (B : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b t : Pair) (X : Base.Data L) :=
  Fast.Refine.Latitude.Tableau.run (r:=L.rows) (c:=L.cols) T D (Base.vertical L) X
    (table g b.1) depth fuel R M ||
  Fast.Refine.Latitude.Tableau.run (r:=L.rows) (c:=L.cols) T D (Base.vertical L) X
    (table g b.1) (depth+2) fuel R M ||
  backup B b t fuel

def assignedTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let f := assigned B L D T (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.radical D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def panelled (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    assignedTest (First.Anisotropic.grid s w) B depth fuel

theorem panelled_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    panelled B s w depth fuel = valid B s w depth fuel := by
  rw [← speed_eq]
  have hs : ∀ (A : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1)),
      assigned A L D (Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D) = process A L D := by
    intro A L D
    funext g R i j M b t X
    simp only [assigned,process,Fast.Refine.Latitude.Tableau.run_eq]
  simp only [panelled,speed,assignedTest,fastTest,Fast.Refine.Panel.radical_eq]
  rw [hs B (First.Anisotropic.grid s w) (Fast.FixedRows.board (First.Anisotropic.grid s w))]
end Chart.Latitude.Cover.Split
end
end N18.Interpolation.LabelLaw.Ball
