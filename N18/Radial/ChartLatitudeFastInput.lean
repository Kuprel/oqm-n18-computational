import N18.Radial.ChartLatitudeFastDesk
import N18.Radial.ChartFirstFixedRowsProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover
open Mesh North Chart.Lattice First Fast.Refine


def printInput (L : Layout) (B : Chart.Series.Block) :=
  let S := Fixed.Series.stride B
  Fast.Input.mk (Fast.Branch.sweeps Batch.outerEngine B)
    (Fast.cache fun i => Fast.encodeSizes (S.sizes L i))

theorem printInput_eq (L : Layout) (B : Chart.Series.Block) :
    printInput L B = First.Anisotropic.input L B := by
  simp only [printInput,Fast.Branch.sweeps_eq,First.Anisotropic.input]


def fastTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let f := process L D (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.quick D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def speed (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    fastTest (First.Anisotropic.grid s w) B depth fuel

theorem speed_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    speed B s w depth fuel = valid B s w depth fuel := by
  simp only [speed,valid,fastTest,test,Fast.FixedRows.board_eq,
    Fast.FixedAngle.board_eq,Fast.Refine.Panel.quick_eq,printInput_eq]

end Chart.Latitude.Cover
end
end N18.Interpolation.LabelLaw.Ball
