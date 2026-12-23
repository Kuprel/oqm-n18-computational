import N18.Radial.ChartMidMeridianSpanData

namespace N18.Radial.TinyNative.Delta.Meridian.Span
open Shifted Quick N18.Radial.Fast

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem sample_eq (D : Key → Node) (g : Base) (r : Rates) (B : Cell)
    (n : ℕ) (width : ℚ) :
    (let P := B.point g
     let d := if B.a then (Forge.sheets r g).1 else (Forge.sheets r g).2
     let w := cue r d B.p.b.k P.f (P.e.flip B.a)
     if B.possible g P width then
       let A : Panel := ⟨pane (Outline.family D) B.p.b P,B.p.u,1/2^n,
         charge g r (Forge.sheets r g) w B P⟩
       some (Table.fill ⟨A,moments P B.p.b.a Word.one (B.p.u-B.p.l)⟩)
     else none) = (drawMean D g r B n width).map Meter.fill := by
  simp only [Forge.choice_eq,pane_eq,charge_eq,Table.fill_eq,drawMean]
  split <;> rfl

theorem draw_eq (D : Key → Node) (g : Base) (r : Rates) (T : Track) (F : Fence) :
    draw (Outline.family D) g r (Forge.sheets r g) T F =
      ((Surf.ring F.n).filterMap (sectionAt D g r T F)).map Meter.fill := by
  simp only [draw,List.map_filterMap]
  congr 1
  funext a
  exact sample_eq D g r ⟨⟨⟨T.k,T.b,T.pos,a⟩,F.l,F.u⟩,T.e,T.a⟩ F.n T.width

theorem book_eq (D : Key → Node) (g : Base) (r : Rates) (ts : List Track) :
    book D g r ts = Meter.arrange (Shifted.book D g r ts) := by
  simp only [book,Shifted.book,Meter.arrange,List.map_flatMap]
  congr 1
  funext T
  congr 1
  exact funext (draw_eq D g r T)

end N18.Radial.TinyNative.Delta.Meridian.Span
