import N18.Radial.ChartTinySliverPaid
import N18.Radial.MosaicCoverage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers 

namespace SliverRows

def run : Mosaic.Run := ⟨2030,0,20000,100⟩

theorem present : run ∈ Mosaic.row15.runs ∧ Mosaic.row15.source = 130 ∧
    Mosaic.row15.mode = true ∧ Mosaic.row15 ∈
    ((Mosaic.sheets true).getLastD ⟨0,0,[]⟩).rows := by
  exact ⟨List.mem_cons_self ..,rfl,rfl,List.mem_cons_self ..⟩

theorem tip {j : ℕ} (hj : 97 ≤ j) (hn : j < run.n) :
    199999999/200000000 ≤ Mosaic.tiltUnit (Mosaic.edge Mosaic.row15 run j) := by
  have hn' : j < 100 := hn
  have h : j = 97 ∨ j = 98 ∨ j = 99 := by omega
  rcases h with rfl|rfl|rfl <;>
    norm_num [Mosaic.tiltUnit,Mosaic.edge,Mosaic.row15,run]

/-- The final three intervals of the quadratic tilt grid, at every bias
between zero and two millionths. -/
theorem paid {j : ℕ} (hj : 97 ≤ j) (hn : j < run.n)
    {p t : ℝ} (hc : Mosaic.InCell Mosaic.row15 run j t (2*p-1))
    (hp : 1/2 ≤ p) (hq : p ≤ 53/100) (ht : t ∈ Icc (0:ℝ) 1)
    {E : Set Frame} (he : Shape E) : Offers.paid hp hq ht E := by
  refine Tiny.Cap.Sliver.inner_paid hp hq ht ?_ ((tip hj hn).trans hc.1.1) he
  have h := hc.2.2
  norm_num [run,Mosaic.biasUnit] at h
  unfold N18.bias
  linarith only [h]

end SliverRows

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
