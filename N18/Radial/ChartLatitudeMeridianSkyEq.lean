import N18.Radial.ChartLatitudeMeridianSky
import N18.Radial.ChartLatitudeMeridianJointRegion
import N18.Radial.ChartMidMeridianSpanProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint
open Pole Quick

theorem field_eq (D : TinyNative.Key → TinyNative.Node) (g : Base)
    (r : TinyNative.Delta.Rates) (s : Fence) (a : Arc) :
    Sky.field (Outline.family D) g r (Forge.sheets r g) s a = Journal.field D g r s.l s.u a := by
  simp only [Sky.field,Outline.mask_eq,Journal.field,Vane.sheet,lead,follow]
  let b := BandData.mk .axis true true a
  change Meridian.Sector.mk ⟨_,_,_,
    Forge.toll r g (Forge.sheets r g) b (b.shift s.l s.u) (sweepAt g b s.l s.u) b.flag,
    Forge.toll r g (Forge.sheets r g) b (b.shift s.l s.u) (sweepAt g b s.l s.u) (!b.flag),_,_⟩ _ _ _ = _
  rw [Forge.toll_eq,Forge.toll_eq]
  rfl

theorem sky_eq (D : TinyNative.Key → TinyNative.Node) (g : Base)
    (r : TinyNative.Delta.Rates) (ss : List Fence) (ts : List Track) :
    Sky.build D g r ss ts = Journal.build D g r ss ts := by
  have e (s : Fence) :
      Sky.field (Outline.family D) g r (Forge.sheets r g) s = Journal.field D g r s.l s.u :=
    funext (field_eq D g r s)
  simp only [Sky.build,Journal.build,Span.book_eq,e]

end Grid.Joint
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
