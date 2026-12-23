import N18.Radial.ChartLatitudeMint
import N18.Radial.ChartMidGlenProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


def cruise (B : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (F : Fast.Refine.Latitude.Forest.Trees L.rows)
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b t : Pair) (X : Base.Data L) :=
  let charge (d : ℕ) :=
    let Z : Test L.rows L.cols := ⟨D,X,Base.vertical L,Fast.Word.zero,false,d⟩
    let xs := Fast.Refine.Latitude.Glen.collect T F Z (table g b.1)
    Fast.Refine.Latitude.Purse.pay xs R M fuel
  charge depth || charge (depth+2) ||
  ReserveDepth.sealedPay (refineCell B b t) 9460 12600 8 fuel

def briskTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := cruise B L D T F (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.orchard D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def brisk (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    briskTest (First.Anisotropic.grid s w) B depth fuel

theorem brisk_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    brisk B s w depth fuel = valid B s w depth fuel := by
  rw [← minted_eq]
  have h : cruise = token := by
    funext A L D T F g R d f M b t X
    simp only [cruise,token,Fast.Refine.Latitude.Purse.run,Fast.Refine.Latitude.Glen.collect_eq]
  simp only [brisk,minted,briskTest,mintTest,h]

end Chart.Latitude.Cover.Split

namespace Chart.First.Inland.Bookends
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


def wooded (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (F : Fast.Refine.Latitude.Forest.Trees L.rows)
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market × Fast.Market) (b _t : Chart.Latitude.Cover.Pair) (X : Base.Data L) :=
  let H := Chart.Latitude.Cover.table g b.1
  let prepare (d : ℕ) :=
    let Z : Test L.rows L.cols := ⟨D,X,Base.vertical L,Fast.Word.zero,false,d⟩
    Fast.Refine.Latitude.Glen.collect T F Z H
  let xs := prepare depth
  let ys := Thunk.mk fun _ => prepare (depth+2)
  let pay x m := Fast.Refine.Latitude.Purse.pay x R m fuel
  decide (b.1 ≤ 60000 ∧ b.2 ≤ 60000) &&
    (pay xs M.1 || pay ys.get M.1) && (pay xs M.2 || pay ys.get M.2)

def woodTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := wooded L D T F (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.orchard D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts market f


def wood (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    woodTest (First.Anisotropic.grid s w) B depth fuel

theorem wood_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    wood B s w depth fuel = valid B s w depth fuel := by
  rw [← coin_eq]
  have h : wooded = coined := by
    funext L D T F g R d f M b t X
    simp only [wooded,coined,Fast.Refine.Latitude.Glen.collect_eq]
  simp only [wood,coin,woodTest,coinTest,h]

end Chart.First.Inland.Bookends
end
end N18.Interpolation.LabelLaw.Ball
