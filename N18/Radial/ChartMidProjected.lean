import N18.Radial.ChartMidShots

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real Mesh

theorem Pane.Good.limits {P : Pane} (p : P.Good) :
    P.a ∈ Icc 0 π ∧ P.b ∈ Icc 0 π ∧ P.c ∈ Icc 0 π ∧ P.d ∈ Icc 0 π :=
  ⟨⟨p.low,by linarith only [p.rise,p.high,pi_pos]⟩,
   ⟨p.low.trans p.rise.le,by linarith only [p.high,pi_pos]⟩,
   ⟨p.start,p.run.le.trans p.stop⟩,⟨p.start.trans p.run.le,p.stop⟩⟩

theorem Pane.Good.lat_mem {P : Pane} (p : P.Good) {R : Frame} (hr : R ∈ P.region) :
    latitude R ∈ Icc P.a P.b := by
  have l : sin P.a ≤ Hats.height R := hr.1.1.le
  have r : Hats.height R ≤ sin P.b := hr.1.2
  have x := arcsin_le_arcsin l
  have y := arcsin_le_arcsin r
  rw [arcsin_sin (by linarith only [p.low,pi_pos]) (p.rise.le.trans p.high)] at x
  rw [arcsin_sin (by linarith only [p.low,p.rise,pi_pos]) p.high] at y
  exact ⟨x,y⟩

namespace Edges

theorem projected_ok {w : Site} {P : Pane} {E : Edges} {x y : ℝ}
    (hw : w.Valid) (k : Bool) (p : P.Good) (h : E.Matches P 13)
    (hx : x ∈ Icc P.a P.b) (hy : y ∈ Icc P.c P.d) :
    (E.projected (w.axisWords k)).Holds (coord w.c w.t k x y) := by
  let I := E.points (w.axisWords k)
  obtain ⟨a,b,c,d⟩ := p.limits
  have ac : I.Holds (coord w.c w.t k P.a P.c) :=
    ((shot_ok hw k h.1 h.2.2.1 a c).left _).left _
  have ad : I.Holds (coord w.c w.t k P.a P.d) :=
    ((shot_ok hw k h.1 h.2.2.2 a d).right _).left _
  have bc : I.Holds (coord w.c w.t k P.b P.c) :=
    ((shot_ok hw k h.2.1 h.2.2.1 b c).left _).right _
  have bd : I.Holds (coord w.c w.t k P.b P.d) :=
    ((shot_ok hw k h.2.1 h.2.2.2 b d).right _).right _
  have v (s : ℝ) (hs : |s| ≤ 1) (m : ℝ) (f : ∀ t, I.Holds t → s*t ≤ m) :=
    Chord.segment (Site.rising hw hs k y) zero_le_one
      (Chord.segment (Site.lateral hw hs k P.a) zero_le_one (f _ ac) (f _ ad) hy)
      (Chord.segment (Site.lateral hw hs k P.b) zero_le_one (f _ bc) (f _ bd) hy) hx
  have l := v (-1) (by norm_num) (-real I.low)
    (fun _ e => by rw [neg_one_mul]; exact neg_le_neg e.1)
  have u := v 1 (by norm_num) (real I.high) (fun _ e => by rw [one_mul]; exact e.2)
  have t := add_le_add (drift_ok h.1 h.2.1 p.rise.le)
    (drift_ok h.2.2.1 h.2.2.2 p.run.le)
  change (I.pad _).Holds _
  simp only [Span.Holds,Span.pad,real_sub,real_add,Set.mem_Icc]
  constructor <;> linarith only [l,u,t]

end Edges

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
