import N18.Radial.ChartMidDuet

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open N18.Radial.Fast (cache save4 at4)

namespace Stored
open Shelf (Arc)

def stub := Shelf.arc 0 0

/-- An interval with deferred quadrature nodes. Its endpoint information is
available for subdivision tests before any quadrature order is selected. -/
structure SpanArc where
  band : Arc
  k2 : Thunk (Knots 2 MidCalc.Circle)
  k3 : Thunk (Knots 3 MidCalc.Circle)
  k4 : Thunk (Knots 4 MidCalc.Circle)
  k5 : Thunk (Knots 5 MidCalc.Circle)
  k7 : Thunk (Knots 7 MidCalc.Circle)

def make (a b : ℤ) : SpanArc :=
  ⟨{stub with a := a,b := b,left := circular a,mid := circular ((a+b)/2),right := circular b},
   Thunk.mk (fun _ => knots (Rule.rule2.compass a b)),
   Thunk.mk (fun _ => knots (Rule.rule3.compass a b)),
   Thunk.mk (fun _ => knots (Rule.rule4.compass a b)),
   Thunk.mk (fun _ => knots (Rule.rule5.compass a b)),
   Thunk.mk (fun _ => knots (Rule.rule7.compass a b))⟩

def SpanArc.view (x : SpanArc) : Arc :=
  {x.band with k2 := x.k2.get,k3 := x.k3.get,k4 := x.k4.get,k5 := x.k5.get,k7 := x.k7.get}

theorem view_make (a b : ℤ) : (make a b).view = Shelf.arc a b := rfl

inductive Fork
  | leaf (a : SpanArc)
  | pair (a : SpanArc) (l r : Fork)

def Fork.root : Fork → SpanArc
  | .leaf v | .pair v _ _ => v

def Fork.lower : Fork → Fork
  | .leaf v => .leaf v
  | .pair _ l _ => l

def Fork.upper : Fork → Fork
  | .leaf v => .leaf v
  | .pair _ _ r => r

def grow : ℕ → ℤ → ℤ → Fork
  | 0,a,b => .leaf (make a b)
  | n+1,a,b =>
    let j := (a+b)/2
    .pair (make a b) (grow n a j) (grow n j b)

def Fork.expand : Fork → Shelf.AxisTree
  | .leaf x => .leaf x.view
  | .pair x l r => .pair x.view l.expand r.expand

theorem expand_root (x : Fork) : x.expand.root = x.root.view := by cases x <;> rfl

theorem expand_lower (x : Fork) : x.expand.lower = x.lower.expand := by cases x <;> rfl

theorem expand_upper (x : Fork) : x.expand.upper = x.upper.expand := by cases x <;> rfl

theorem expand_grow (n : ℕ) (a b : ℤ) :
    (grow n a b).expand = Shelf.grow n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [grow,Shelf.grow,Fork.expand,ih,view_make]

end Stored

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
