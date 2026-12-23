import N18.Radial.ChartSeriesTrim

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


inductive Tree where
  | leaf (total : Interval) (p : List Interval)
  | node (total : Interval) (left right : Tree)

namespace Tree

def whole : Tree → Interval
  | .leaf v _ => v
  | .node v _ _ => v

def Fits : Tree → ℝ → ℝ → Prop
  | .leaf v p,x,y => v.Holds y ∧ Covers p x y
  | .node v l r,x,y => v.Holds y ∧ (x ≤ 1/2 → l.Fits (2*x) y) ∧
    (1/2 ≤ x → r.Fits (2*x-1) y)

theorem Fits.whole {T : Tree} {x y : ℝ} (h : T.Fits x y) : T.whole.Holds y := by
  cases T <;> exact h.1

def merge (l r : Tree) : Tree := node (l.whole.hull r.whole) l r

theorem merge_ok {l r : Tree} {x y : ℝ} (hl : x ≤ 1/2 → l.Fits (2*x) y)
    (hr : 1/2 ≤ x → r.Fits (2*x-1) y) : (merge l r).Fits x y := by
  refine ⟨?_,hl,hr⟩
  rcases le_total x (1/2) with a|a
  · exact (hl a).whole.hull_left _
  · exact (hr a).whole.hull_right _

def terminal (p : List Interval) := leaf (evaluate full p) p

theorem terminal_ok {p : List Interval} {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hp : Covers p x y) : (terminal p).Fits x y :=
  ⟨evaluate_ok (full_ok hx) hp,hp⟩

end Tree

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
