import N18.Radial.ChartLatitudeTrade
import N18.Radial.ChartLatitudeForest
import N18.Radial.ChartMidAuctionProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Bookends
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


def pooled (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (F : Fast.Refine.Latitude.Forest.Trees L.rows)
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market × Fast.Market) (b _t : Chart.Latitude.Cover.Pair) (X : Base.Data L) :=
  let H := Chart.Latitude.Cover.table g b.1
  let prepare (d : ℕ) :=
    let Z : Test L.rows L.cols := ⟨D,X,Base.vertical L,Fast.Word.zero,false,d⟩
    Fast.Refine.Latitude.Forest.collect T F Z H
  let xs := prepare depth
  let ys := Thunk.mk fun _ => prepare (depth+2)
  let pay x m := Fast.Refine.Latitude.Vault.settle x
      (Fast.Refine.Latitude.Solve.flatten (Fast.Refine.Latitude.Vault.guides x R m fuel)) R m
  decide (b.1 ≤ 60000 ∧ b.2 ≤ 60000) &&
    (pay xs M.1 || pay ys.get M.1) && (pay xs M.2 || pay ys.get M.2)

def poolTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := pooled L D T F (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.rooted D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts market f


def pool (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    poolTest (First.Anisotropic.grid s w) B depth fuel

theorem pool_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    pool B s w depth fuel = valid B s w depth fuel := by
  have h (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
      (g : Fast.Cache 13 ℤ) (R : Reserve) :
      pooled L D (Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D)
        (Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)) g R depth fuel =
        traded L D g R depth fuel := by
    funext M b t X
    let H := Chart.Latitude.Cover.table g b.1
    let q := Fast.Refine.Latitude.Forest.run (r:=L.rows) (c:=L.cols)
      (Fast.Refine.Latitude.Depot.board D)
      (Fast.Refine.Latitude.Forest.prepare D (Base.vertical L) (depth+2)) D (Base.vertical L) X H
    have e (n : ℕ) (hn : n ≤ depth+2) :
        q n = Fast.Refine.Latitude.Auction.run (r:=L.rows) (c:=L.cols) D (Base.vertical L) X H n := by
      rw [Fast.Refine.Latitude.Auction.run_eq]
      exact Fast.Refine.Latitude.Forest.run_eq (r:=L.rows) (c:=L.cols) D _ _ _ n _ hn
    change (decide (b.1 ≤ 60000 ∧ b.2 ≤ 60000) &&
      (q depth fuel R M.1 || q (depth+2) fuel R M.1) &&
      (q depth fuel R M.2 || q (depth+2) fuel R M.2)) = _
    rw [e depth (by omega),e (depth+2) le_rfl]
    rfl
  rw [← trade_eq]
  simp only [pool,poolTest,trade,tradeTest,Fast.Refine.Panel.rooted_eq,Fast.Refine.Panel.radical_eq]
  congr 2
  exact h _ _ _ _

end Chart.First.Inland.Bookends
end
end N18.Interpolation.LabelLaw.Ball
