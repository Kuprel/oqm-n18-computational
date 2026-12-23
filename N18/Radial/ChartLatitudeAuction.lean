import N18.Radial.ChartLatitudeRadical
import N18.Radial.ChartLatitudeSafeguard
import N18.Radial.ChartMidAuctionProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def offered (B : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b t : Pair) (X : Base.Data L) :=
  Fast.Refine.Latitude.Auction.run (r:=L.rows) (c:=L.cols) D (Base.vertical L) X
    (table g b.1) depth fuel R M ||
  Fast.Refine.Latitude.Auction.run (r:=L.rows) (c:=L.cols) D (Base.vertical L) X
    (table g b.1) (depth+2) fuel R M ||
  backup B b t fuel

def offeredTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let f := offered B L D (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.radical D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def buy (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    offeredTest (First.Anisotropic.grid s w) B depth fuel

theorem buy_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    buy B s w depth fuel = valid B s w depth fuel := by
  rw [← speed_eq]
  have hs : offered = process := by
    funext A L D g R i j M b t X
    simp only [offered,process,Fast.Refine.Latitude.Auction.run_eq]
  simp only [buy,speed,offeredTest,fastTest,hs,Fast.Refine.Panel.radical_eq]
end Chart.Latitude.Cover.Split
end
end N18.Interpolation.LabelLaw.Ball
