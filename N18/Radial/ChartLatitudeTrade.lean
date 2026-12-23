import N18.Radial.ChartLatitudeJointEnds
import N18.Radial.ChartMidAuctionProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Bookends
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


def traded (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market × Fast.Market) (b _t : Chart.Latitude.Cover.Pair) (X : Base.Data L) :=
  let H := Chart.Latitude.Cover.table g b.1
  let prepare (d : ℕ) :=
    let Z : Test L.rows L.cols := ⟨D,X,Base.vertical L,Fast.Word.zero,false,d⟩
    (Fast.Refine.Latitude.Timber.collect Z H).reverse
  let xs := prepare depth
  let ys := Thunk.mk fun _ => prepare (depth+2)
  let pay x m := Fast.Refine.Latitude.Bracket.settle x
      (Fast.Refine.Latitude.Solve.flatten (Fast.Refine.Latitude.Auction.guides x R m fuel)) R m
  decide (b.1 ≤ 60000 ∧ b.2 ≤ 60000) &&
    (pay xs M.1 || pay ys.get M.1) && (pay xs M.2 || pay ys.get M.2)

def tradeTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let f := traded L D (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.radical D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts market f


def trade (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    tradeTest (First.Anisotropic.grid s w) B depth fuel

theorem trade_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    trade B s w depth fuel = valid B s w depth fuel := by
  have h : traded = paired := by
    funext L D g R i f M b t X
    unfold traded paired
    rw [Fast.Refine.Latitude.Auction.guides_eq]
    simp only [Fast.Refine.Latitude.Bracket.settle_eq]
  rw [← dual_eq]
  simp only [trade,tradeTest,h,dual,dualTest]

end Chart.First.Inland.Bookends
end
end N18.Interpolation.LabelLaw.Ball
