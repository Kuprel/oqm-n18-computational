import N18.Radial.ChartMidShared
import N18.Radial.ChartMidRasterProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

def Strip.terms {k : ℕ} (L : Strip) (dual : Bool) (B : Block 88 (k+1)) : Terms :=
  let A := Mat.board (L.signed dual B)
  ⟨A,Limit.total A,Limit.trend A⟩

def Strip.packet (L : Strip) (E : Edges) (X : Summary) : Packet :=
  ⟨panel L E,X,E.areaI,Edges.drift E.c E.d⟩

theorem Strip.price_eq {k : ℕ} (L : Strip) (E : Edges) (X : Summary)
    (dual : Bool) (B : Block 88 (k+1)) (f : Bool) (d : ℤ) :
    (L.packet E X).price (L.terms dual B) f d =
      (Ticket.issue (L.board dual B) (Limit.joint L E) E X f d).compute X.matrix := by
  simp only [packet,terms,Mat.board_eq]
  rfl

theorem Reliable.batch {k : ℕ} {P : Pane} {E : Edges} {w : Site} {L : Strip}
    {X : Summary} {d : ℤ} (g : Reliable w L P X E)
    (p : P.Good) (h : E.Matches P 13) (l : P.within L) (hw : w.Valid)
    (dual : Bool) (B : Block 88 (k+1)) (f : Bool) (hd : 0 < d) :
    Prices w (points dual (shellReal B)) L.straight L.positive P.region
      ((Book.decode ((L.packet E X).price (L.terms dual B) f d)).compose L.select) := by
  rw [Strip.price_eq,← Ticket.correct]
  exact g.charge p h l hw dual B f hd

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
