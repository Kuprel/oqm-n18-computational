import N18.Radial.ChartLatitudeReserveDepth
import N18.Radial.ChartMidJetJointPanelProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Cover.ReserveDepth
open Mesh North Chart.Lattice Chart.Series First First.Anisotropic Fast.Refine Box

def directTest (L : Layout) (B : Chart.Series.Block) (depth fuel : ℕ) :=
  let D := Fast.FixedRows.board L
  let I := printInput L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  let f := process L D (slopes B) (allowance D) depth fuel
  Fast.Refine.Panel.joint D I J First.Anisotropic.code B.c₀ B.cs B.t₀ B.ts quote f


def direct (B : Chart.Series.Block) (s w depth fuel : ℕ) :=
  decide (0 < s) && B.valid && Fixed.Series.limits B &&
    directTest (First.Anisotropic.grid s w) B depth fuel


theorem direct_eq (B : Chart.Series.Block) (s w depth fuel : ℕ) :
    direct B s w depth fuel = valid B s w depth fuel := by
  rw [← speed_eq]
  simp only [direct,speed,directTest,fastTest,printInput,Fast.Refine.Panel.joint_branch]

end Chart.Latitude.Cover.ReserveDepth

end
end N18.Interpolation.LabelLaw.Ball
