import N18.Radial.ChartMidStations
import N18.Radial.ChartMidSectorBatch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open N18.Radial.Fast (cache)

namespace Compass

def ratio (t : ℚ) : Stations.Position := ⟨t.den-t.num,t.num,t.den⟩

theorem locate_eq (t : ℚ) (a b : ℤ) :
    Stations.locate (ratio t) a b =
      Fixed.Circle.round ((1-t)*Fixed.Circle.val a + t*Fixed.Circle.val b) := by
  have hd : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have hs : (Fixed.Circle.scale:ℚ) ≠ 0 := by norm_num [Fixed.Circle.scale]
  dsimp only [Stations.locate,ratio,Fixed.Circle.round,Fixed.Circle.val]
  rw [← Rat.floor_intCast_div_natCast]
  apply congrArg Int.floor
  push_cast
  calc
    _ = (1-(t.num:ℚ)/t.den)*a + ((t.num:ℚ)/t.den)*b := by field_simp
    _ = _ := by rw [Rat.num_div_den]; field_simp

def store {n : ℕ} (J : Rule n) : Stations.Rule n :=
  ⟨knots fun i s => ratio (J.position i s),cache J.masses⟩

theorem pick_eq {n : ℕ} (J : Rule n) (a b : ℤ) :
    Stations.pick (store J) a b = knots (J.compass a b) := by
  simp only [Stations.pick,store,knot_eq,locate_eq]
  rfl

def weights : Stations.Rules :=
  ⟨store Rule.rule2,store Rule.rule3,store Rule.rule4,store Rule.rule5,store Rule.rule7⟩

def arc (x : Stations.Band) : Stored.SpanArc :=
  ⟨{Stored.stub with a := x.edge.a,b := x.edge.b,left := x.edge.left,mid := x.mid,right := x.edge.right},x.k2,x.k3,x.k4,x.k5,x.k7⟩

theorem segment_eq (a b : ℤ) :
    arc (Stations.segment weights a b (circular a) (circular ((a+b)/2)) (circular b)) =
      Stored.make a b := by
  simp only [arc,Stations.segment,weights,pick_eq,Stored.make]

def tree : Stations.Tree → Stored.Fork
  | .leaf x => .leaf (arc x)
  | .pair x a b => .pair (arc x) (tree a) (tree b)

theorem root_eq (x : Stations.Tree) : (tree x).root = arc x.root := by cases x <;> rfl

theorem low_eq (x : Stations.Tree) : (tree x).lower = tree x.low := by cases x <;> rfl

theorem high_eq (x : Stations.Tree) : (tree x).upper = tree x.high := by cases x <;> rfl

theorem build_eq (n : ℕ) (a b : ℤ) :
    tree (Stations.build weights n a b) = Stored.grow n a b := by
  unfold Stations.build
  induction n generalizing a b with
  | zero => simp only [Stations.refine,tree,segment_eq,Stored.grow]
  | succ n ih => simp only [Stations.refine,tree,segment_eq,Stored.grow,ih]

end Compass

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
