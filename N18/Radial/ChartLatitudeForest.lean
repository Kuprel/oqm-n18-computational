import N18.Radial.ChartLatitudeVault
import N18.Radial.ChartMidForestProof
namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def gatheredWide (B : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (F : Fast.Refine.Latitude.Forest.Trees L.rows)
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b t : Pair) (X : Base.Data L) :=
  Fast.Refine.Latitude.Forest.run (r:=L.rows) (c:=L.cols) T F D (Base.vertical L) X
    (table g b.1) depth fuel R M ||
  Fast.Refine.Latitude.Forest.run (r:=L.rows) (c:=L.cols) T F D (Base.vertical L) X
    (table g b.1) (depth+2) fuel R M ||
  ReserveDepth.sealedPay (refineCell B b t) 9460 12600 8 fuel

def gatheredWideTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := gatheredWide B L D T F (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.rooted D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def arbored (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    gatheredWideTest (First.Anisotropic.grid s w) B depth fuel

theorem arbored_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    arbored B s w depth fuel = valid B s w depth fuel := by
  rw [← speed_eq]
  have hs : ∀ (A : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1)) (g : Fast.Cache 13 ℤ) (R : Reserve) (n m : ℕ),
      gatheredWide A L D (Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D)
        (Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (n+2)) g R n m =
      process A L D g R n m := by
    intro A L D g R n m
    funext M b t X
    unfold gatheredWide process
    rw [Fast.Refine.Latitude.Forest.run_eq (r:=L.rows) (c:=L.cols) D (Base.vertical L) X (table g b.1) n (n+2) (by omega),
        Fast.Refine.Latitude.Forest.run_eq (r:=L.rows) (c:=L.cols) D (Base.vertical L) X (table g b.1) (n+2) (n+2) le_rfl,
        backup,ReserveDepth.sealedPay_eq]
  simp only [arbored,speed,gatheredWideTest,fastTest,Fast.Refine.Panel.rooted_eq]
  congr 2
  exact hs B (First.Anisotropic.grid s w) (Fast.FixedRows.board (First.Anisotropic.grid s w))
    (slopes B) (allowance (Fast.FixedRows.board (First.Anisotropic.grid s w))) depth fuel
end Chart.Latitude.Cover.Split
end
end N18.Interpolation.LabelLaw.Ball
