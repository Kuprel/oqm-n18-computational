import N18.Radial.ChartLatitudePool
import N18.Radial.ChartMidLaurelProof

namespace N18.Radial.Fast.Refine.Panel

variable {r : Fin 13 → Nat} {k : Nat} {P : Type}

/-- The transposed edges and leaf coefficients are shared over all input rows. -/
def orchard (D : Board r k) (I : Input) (J : Edges.Store) (code : Nat → Word)
    (c : Nat) (cs : List Nat) (t : Nat) (ts : List Nat)
    (prepare : Side → P) (check : Check r k P) :=
  let m := ShortProduct.Joint.load (I.sweeps.get 0).source J
  let f := ShortProduct.Couplet.prepare m
  collectRows (fun x y => ShortProduct.Laurel.field D I (code x) (code y) f)
    c cs t ts prepare check

theorem orchard_eq (D : Board r k) (I : Input) :
    orchard (P:=P) D I = joint D I := by
  funext J code c cs t ts base run
  simp only [orchard,joint,ShortProduct.Laurel.field_eq,ShortProduct.Trunk.field_eq,ShortProduct.Radical.field_eq]

end N18.Radial.Fast.Refine.Panel


namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


def orchardTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := gatheredWide B L D T F (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.orchard D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def treed (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    orchardTest (First.Anisotropic.grid s w) B depth fuel

theorem treed_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    treed B s w depth fuel = valid B s w depth fuel := by
  rw [← arbored_eq]
  simp only [treed,arbored,orchardTest,gatheredWideTest,Fast.Refine.Panel.orchard_eq,Fast.Refine.Panel.rooted_eq]

end Chart.Latitude.Cover.Split

namespace Chart.First.Inland.Bookends
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


def groveTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := pooled L D T F (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.orchard D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts market f


def grove (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    groveTest (First.Anisotropic.grid s w) B depth fuel

theorem grove_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    grove B s w depth fuel = valid B s w depth fuel := by
  rw [← pool_eq]
  simp only [grove,pool,groveTest,poolTest,Fast.Refine.Panel.orchard_eq,Fast.Refine.Panel.rooted_eq]

end Chart.First.Inland.Bookends
end
end N18.Interpolation.LabelLaw.Ball
