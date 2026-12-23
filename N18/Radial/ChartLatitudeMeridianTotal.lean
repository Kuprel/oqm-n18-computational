import N18.Radial.ChartLatitudeMeridianCover
import N18.Radial.ChartTinyFocusCertified

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Meridian
set_option maxRecDepth 4096

namespace LatitudeBand
open Arch

def priceList (g : Base) (r : TinyNative.Delta.Rates) (ss : List Fence)
    (p w : Axis → ℚ) (s : ℚ) (i : Axis) : ℚ :=
  ((panels ss).map fun z => estimate g r z.b z.l z.u p w s i).sum

theorem total {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates}
    {ss : List Fence} {u : ℚ} (h : Setup g Q.T) (k : Prepared r Q)
    (hs : reaches u 0 ss = true) (p w : Axis → ℚ) (s : ℚ) :
    Charges (active Q p w (window Q.T u))
      (fun i => (priceList g r ss p w s i : ℝ)) := by
  intro i
  simp only [priceList,Rat.cast_list_sum,List.map_map,Function.comp_def]
  refine Major.list (S := fun z => active Q p w (patch Q.T z))
    (c := fun z : Plot => (estimate g r z.b z.l z.u p w s i : ℝ)) (panels ss) ?_ ?_
  · intro z hz
    obtain ⟨hg,hn,hl⟩ := plots hs hz
    exact charges h k hg hn hl p w s i
  intro x hx
  obtain ⟨z,hz,hx'⟩ := cover Q.T hs hx.1
  exact ⟨z,hz,hx',hx.2⟩

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
