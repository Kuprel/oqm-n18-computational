import N18.Radial.ChartMidMeridianTravelSample

namespace N18.Radial.TinyNative.Delta.Meridian.Travel
open Shifted Quick Fast
open N18.Radial.TinyNative.Delta.Meridian.Basis (floor_eq rat_eq scaled_rat)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Pole.Native (get_ofFn)
open N18.Interpolation.LabelLaw.Ball.Chart.Tiny.Arch.Fleet (radix_pos radix_q)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem draw_eq (H : Outline.Family) (g : Base) (r : Rates)
    (pair : Forge.Settings × Forge.Settings) (T : Track) (F : Fence) :
    draw H g r pair T F = Span.draw H g r pair T F := by
  simp only [draw,Span.draw]
  congr 1
  funext a
  let B : Cell := ⟨⟨⟨T.k,T.b,T.pos,a⟩,F.l,F.u⟩,T.e,T.a⟩
  let P := B.point g
  let d := if T.a then pair.1 else pair.2
  let w := Span.cue r d T.k P.f (P.e.flip T.a)
  exact sample_eq H g r pair B P w F.n T.width

theorem book_eq (D : Key → Node) (g : Base) (r : Rates) (ts : List Track) :
    book D g r ts = Span.book D g r ts := by
  have e (T : Track) : draw (Outline.family D) g r (Forge.sheets r g) T =
      Span.draw (Outline.family D) g r (Forge.sheets r g) T := funext (draw_eq _ _ _ _ T)
  simp only [book,Span.book,e]

end N18.Radial.TinyNative.Delta.Meridian.Travel
