import N18.Radial.ChartMidBisect

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

theorem midpoint_near {a b : ℤ} {x y k : ℝ} (h : Near a x k) (g : Near b y k) :
    Near ((a+b)/2) ((x+y)/2) (k+1) := by
  have t := floor_gap (a+b) 2 (by norm_num)
  push_cast at t
  have q : Near ((a+b)/2) ((real a+real b)/2) 1 := by
    rw [Near,real,real,real,tick,abs_le]
    have hu := unit_cast
    constructor <;> field_simp <;> linarith only [t.1,t.2]
  rw [add_comm k]
  apply q.link
  have e := h.add g
  rw [Near,real_add,abs_le] at e
  rw [abs_le]
  constructor <;> linarith only [e.1,e.2]

namespace Edges

def lower (E : Edges) (across : Bool) : Edges :=
  if across then ⟨E.a,(E.a+E.b)/2,E.c,E.d⟩ else ⟨E.a,E.b,E.c,(E.c+E.d)/2⟩

def upper (E : Edges) (across : Bool) : Edges :=
  if across then ⟨(E.a+E.b)/2,E.b,E.c,E.d⟩ else ⟨E.a,E.b,(E.c+E.d)/2,E.d⟩

variable {E : Edges} {P : Pane} {k r : ℝ}

theorem Matches.mono (h : E.Matches P k) (e : k ≤ r) : E.Matches P r :=
  ⟨h.1.mono e,h.2.1.mono e,h.2.2.1.mono e,h.2.2.2.mono e⟩

theorem Matches.parts (h : E.Matches P k) (s : Bool) :
    (E.lower s).Matches (P.lower s) (k+1) ∧ (E.upper s).Matches (P.upper s) (k+1) := by
  have u := midpoint_near h.1 h.2.1
  have v := midpoint_near h.2.2.1 h.2.2.2
  obtain ⟨a,b,c,d⟩ := h.mono (show k ≤ k+1 by linarith)
  cases s
  · exact ⟨⟨a,b,c,v⟩,⟨a,b,v,d⟩⟩
  · exact ⟨⟨a,u,c,d⟩,⟨u,b,c,d⟩⟩

end Edges

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
