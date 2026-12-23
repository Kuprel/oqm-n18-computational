import N18.Radial.ChartLatitudeJetPanel
import N18.Radial.ChartFirstJetCacheProof
import N18.Radial.ChartFirstFixedBoard
import N18.Radial.ChartLatitudeLedger

namespace N18.Radial.Fast.Refine.Panel

variable {r : Fin 13 → ℕ} {k : ℕ} {P : Type}
variable (D : Board r k) (I : Input) (J : Edges.Store) (code : ℕ → Word)

theorem jet_strip (b : Side) (t : ℕ) :
    strip (fun x y => ShortProduct.JetCache.field D I (code x) (code y) J) b t =
      line D I J (ends code b) (code t) := by
  rw [← ShortProduct.JetCache.line_eq]
  rfl

theorem quick_eq (c : ℕ) (cs : List ℕ) (t : ℕ) (ts : List ℕ)
    (prepare : Side → P) (check : Check r k P) :
    quick D I J code c cs t ts prepare check = batch D I J code c cs t ts prepare check := by
  rw [batch_eq,quick,collectRows_eq]
  simp only [jet_strip]

end N18.Radial.Fast.Refine.Panel


namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover
open Mesh North Chart.Lattice First Fast.Refine

def quickTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedAngle.board L
  let I := First.Anisotropic.input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let f := process L D (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.quick D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def faster (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    quickTest (First.Anisotropic.grid s w) B depth fuel

theorem faster_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    faster B s w depth fuel = valid B s w depth fuel := by
  simp only [faster,valid,quickTest,test,Fast.FixedAngle.board_eq,Fast.Refine.Panel.quick_eq]

end Chart.Latitude.Cover
end
end N18.Interpolation.LabelLaw.Ball
