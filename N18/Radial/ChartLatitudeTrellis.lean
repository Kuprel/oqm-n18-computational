import N18.Radial.ChartLatitudeGlen
import N18.Radial.ChartMidShortLaurelProof

namespace N18.Radial.Fast.Refine.Panel

variable {r : Fin 13 → Nat} {k : Nat} {P : Type}

/-- The transposed edges and leaf coefficients are shared over all input rows. -/
def trellis (D : Board r k) (I : Input) (J : Edges.Store) (code : Nat → Word)
    (c : Nat) (cs : List Nat) (t : Nat) (ts : List Nat)
    (prepare : Side → P) (check : Check r k P) :=
  let m := ShortProduct.Joint.load (I.sweeps.get 0).source J
  let f := ShortProduct.Rack.prepare (ShortProduct.Couplet.prepare m)
  collectRows (fun x y => ShortProduct.ShortLaurel.field D I (code x) (code y) f)
    c cs t ts prepare check

theorem trellis_eq (D : Board r k) (I : Input) :
    trellis (P:=P) D I = orchard D I := by
  funext J code c cs t ts base run
  simp only [trellis,orchard,ShortProduct.ShortLaurel.field_eq]

end N18.Radial.Fast.Refine.Panel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.Split
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box


def rapidTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := cruise B L D T F (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.trellis D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def rapid (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    rapidTest (First.Anisotropic.grid s w) B depth fuel

theorem rapid_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    rapid B s w depth fuel = valid B s w depth fuel := by
  rw [← brisk_eq]
  simp only [rapid,brisk,rapidTest,briskTest,Fast.Refine.Panel.trellis_eq]

end Chart.Latitude.Cover.Split

namespace Chart.First.Inland.Bookends
open Mesh Box North Chart.Lattice Fast.Refine Chart.Latitude Chart.Latitude.Cover


def trellisedTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let T := Fast.Refine.Latitude.Depot.board (r:=L.rows) (c:=L.cols) D
  let F := Fast.Refine.Latitude.Forest.prepare (r:=L.rows) (c:=L.cols) D (Base.vertical L) (depth+2)
  let f := wooded L D T F (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.trellis D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts market f


def trellised (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    trellisedTest (First.Anisotropic.grid s w) B depth fuel

theorem trellised_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    trellised B s w depth fuel = valid B s w depth fuel := by
  rw [← wood_eq]
  simp only [trellised,wood,trellisedTest,woodTest,Fast.Refine.Panel.trellis_eq]

end Chart.First.Inland.Bookends
end
end N18.Interpolation.LabelLaw.Ball
