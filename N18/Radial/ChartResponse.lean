import N18.Radial.ChartMargin

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

open Phase N18.Interpolation.LabelLaw.Ball.Offers
variable (L : Layout)

open Bank

def response (p : L.Sites) (j : Fin 22) (r : Slot) :=
  let u := catalogue j
  L.term p u.straight u.positive u.node r

theorem response_nn (p : L.Sites) (j : Fin 22) (r : Slot) :
    0 ≤ L.response p j r := L.term_pos _ _ _ _ _

def first (p : L.Sites) := startId p.1.1 p.1.2 p.2.1.1
def second (p : L.Sites) := nextId p.1.1 p.1.2 p.2.1.1

theorem separate (p : L.Sites) : L.first p ≠ L.second p := distinct _ _ _

theorem match_left (p : L.Sites) :
    p.1 = ((catalogue (L.first p)).straight,(catalogue (L.first p)).positive) :=
  (lower_key p.1.1 p.1.2 p.2.1.1).1

theorem match_right (p : L.Sites) :
    p.1 = ((catalogue (L.second p)).straight,(catalogue (L.second p)).positive) :=
  (upper_key p.1.1 p.1.2 p.2.1.1).1

theorem on_left (p : L.Sites) (r : Slot) :
    L.response p (L.first p) r =
      max 0 (1-frac p.1.1 p.1.2 p.2.1.1 (sin (L.position p))) *
        majorFactor r L.dx (L.phase p) := by
  have h := L.match_left p
  have a := aliases p.1.1 p.1.2 p.2.1.1 (L.first p) h
  have g := lower_key p.1.1 p.1.2 p.2.1.1
  rw [response,term,if_pos h,slope,if_neg (mt a.1.mp (L.separate p)),if_pos (a.2.mpr rfl)]
  simp only [first,Key.node,g.2.1,g.2.2,frac]

theorem on_right (p : L.Sites) (r : Slot) :
    L.response p (L.second p) r =
      max 0 (frac p.1.1 p.1.2 p.2.1.1 (sin (L.position p)) +
        margin p.1.1 p.1.2 p.2.1.1 (sin (L.position p)) (L.dy p.2.1.1)) *
        majorFactor r L.dx (L.phase p) := by
  have h := L.match_right p
  have a := aliases p.1.1 p.1.2 p.2.1.1 (L.second p) h
  have g := upper_key p.1.1 p.1.2 p.2.1.1
  rw [response,term,if_pos h,slope,if_pos (a.1.mpr rfl)]
  simp only [second,Key.node,boost,g.2.1,g.2.2,frac,margin]

theorem on_rest (p : L.Sites) (j : Fin 22) (r : Slot) (hl : j ≠ L.first p) (hr : j ≠ L.second p) :
    L.response p j r = 0 := by
  simp only [response,term]
  split
  · next h =>
    have a := aliases p.1.1 p.1.2 p.2.1.1 j h
    rw [slope,if_neg (mt a.1.mp hr),if_neg (mt a.2.mp hl),zero_mul]
  · rfl

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball
