import N18.Radial.ChartMidGridProof
import N18.Radial.ChartMidCompass

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real

/-- Integer endpoints for a chart pane, each measured in units of 2⁻⁵⁷. -/
structure Edges where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Edges.Matches (E : Edges) (P : Pane) (r : ℝ) :=
  Near E.a P.a r ∧ Near E.b P.b r ∧ Near E.c P.c r ∧ Near E.d P.d r

variable {n : ℕ} {J : Rule n} {P : Pane} {E : Edges}

def Rule.table (J : Rule n) (w : Site) (E : Edges) :=
  MidCalc.tabulate (w.axisWords true) (w.axisWords false)
    (knots (J.compass E.a E.b)) (knots (J.compass E.c E.d))

def Strip.role (L : Strip) (k : Choice) : Role :=
  ⟨L.steps,L.straight,L.positive,k true,k false⟩

theorem Strip.point (L : Strip) (k : Choice) {w : Site} (hw : w.Valid) (ht : w.Tables)
    {u v : MidCalc.Circle} {x y : ℝ}
    (h₁ : Near u.sin (sin x) 16) (h₂ : Near u.cos (cos x) 16)
    (h₃ : Near v.cos (cos y) 16) (h₄ : |real v.cos| ≤ 1) :
    L.Fitted ((L.role k).entry (atAngles (w.axisWords true) (w.axisWords false) u v))
      w k x y :=
  ⟨L.fraction_near h₁,tones_near h₃,(L.branch k).near hw ht h₁ h₂ h₃ h₄⟩

theorem Edges.compass (h : E.Matches P 13) (p : P.Good) (v : J.Valid)
    (i : Fin n) (s : Bool) :
    Near (J.compass E.a E.b i s).cos (cos (J.point P.x P.u i s)) 16 ∧
    Near (J.compass E.a E.b i s).sin (sin (J.point P.x P.u i s)) 16 ∧
    Near (J.compass E.c E.d i s).cos (cos (J.point P.y P.v i s)) 16 := by
  have ha : P.a ∈ Icc 0 π := ⟨p.low,by linarith only [p.rise,p.high,pi_pos]⟩
  have hb : P.b ∈ Icc 0 π := ⟨p.low.trans p.rise.le,by linarith only [p.high,pi_pos]⟩
  have hc : P.c ∈ Icc 0 π := ⟨p.start,p.run.le.trans p.stop⟩
  have hd : P.d ∈ Icc 0 π := ⟨p.start.trans p.run.le,p.stop⟩
  have a := Rule.compass_ok v h.1 h.2.1 ha hb i s
  have b := Rule.compass_ok v h.2.2.1 h.2.2.2 hc hd i s
  exact ⟨a.1,a.2,b.1⟩

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
