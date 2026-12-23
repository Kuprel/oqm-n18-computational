import N18.Radial.ChartLatitudeRadical
import N18.Radial.ChartLatitudeSafeguard
import N18.Radial.ChartMidTillRunProof
import N18.Radial.ChartMidTrunkFieldProof

namespace N18.Radial.Fast.Refine.Panel

variable {r : Fin 13 → Nat} {k : Nat} {P : Type}

/-- The transposed edges and leaf coefficients are shared over all input rows. -/
def rooted (D : Board r k) (I : Input) (J : Edges.Store) (code : Nat → Word)
    (c : Nat) (cs : List Nat) (t : Nat) (ts : List Nat)
    (prepare : Side → P) (check : Check r k P) :=
  let m := ShortProduct.Joint.load (I.sweeps.get 0).source J
  let f := ShortProduct.Couplet.prepare m
  collectRows (fun x y => ShortProduct.Trunk.field D I (code x) (code y) f)
    c cs t ts prepare check

theorem rooted_eq (D : Board r k) (I : Input) :
    rooted (P:=P) D I = joint D I := by
  funext J code c cs t ts base run
  simp only [rooted,joint,ShortProduct.Trunk.field_eq,ShortProduct.Radical.field_eq]

end N18.Radial.Fast.Refine.Panel


namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


variable {B : Chart.Series.Block} {u : Chart.Series.Cell} {s w depth fuel : ℕ}

def stocked (B : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1))
    (T : Fast.Refine.Latitude.Depot.Roots L.rows L.cols)
    (g : Fast.Cache 13 ℤ) (R : Reserve) (depth fuel : ℕ)
    (M : Fast.Market) (b t : Pair) (X : Base.Data L) :=
  Fast.Refine.Latitude.Till.run (r:=L.rows) (c:=L.cols) T D (Base.vertical L) X
    (table g b.1) depth fuel R M ||
  Fast.Refine.Latitude.Till.run (r:=L.rows) (c:=L.cols) T D (Base.vertical L) X
    (table g b.1) (depth+2) fuel R M ||
  backup B b t fuel

def stockedTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let f := stocked B L D T (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.rooted D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def noted (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    stockedTest (First.Anisotropic.grid s w) B depth fuel

theorem noted_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    noted B s w depth fuel = valid B s w depth fuel := by
  rw [← speed_eq]
  have hs : ∀ (A : Chart.Series.Block) (L : Layout) (D : Fast.Board (fun i => L.rows i+1) (L.cols+1)),
      stocked A L D (Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D) = process A L D := by
    intro A L D
    funext g R i j M b t X
    simp only [stocked,process,Fast.Refine.Latitude.Till.run_eq]
  simp only [noted,speed,stockedTest,fastTest,Fast.Refine.Panel.rooted_eq]
  rw [hs B (First.Anisotropic.grid s w) (Fast.FixedRows.board (First.Anisotropic.grid s w))]
end Chart.Latitude.Cover.Split
end
end N18.Interpolation.LabelLaw.Ball
