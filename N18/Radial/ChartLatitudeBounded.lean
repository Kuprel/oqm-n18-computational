import N18.Radial.ChartLatitudeRadical
import N18.Radial.ChartLatitudeSafeguard
import N18.Radial.ChartMidPlankProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def bounded (B : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b t : Pair) (X : Base.Data L) :=
  Fast.Refine.Latitude.Timber.run (r:=L.rows) (c:=L.cols) D (Base.vertical L) X
    (table g b.1) depth fuel R M ||
  Fast.Refine.Latitude.Timber.run (r:=L.rows) (c:=L.cols) D (Base.vertical L) X
    (table g b.1) (depth+2) fuel R M ||
  backup B b t fuel

def boundedTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let f := bounded B L D (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.radical D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def clear (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    boundedTest (First.Anisotropic.grid s w) B depth fuel

theorem clear_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    clear B s w depth fuel = valid B s w depth fuel := by
  rw [← speed_eq]
  have hs : bounded = process := by
    funext A L D g R i j M b t X
    simp only [bounded,process,Fast.Refine.Latitude.Timber.run_eq]
  simp only [clear,speed,boundedTest,fastTest,hs,Fast.Refine.Panel.radical_eq]
end Chart.Latitude.Cover.Split
end
end N18.Interpolation.LabelLaw.Ball
