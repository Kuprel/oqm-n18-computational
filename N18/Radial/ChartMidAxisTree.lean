import N18.Radial.ChartMidPeakProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Shelf

inductive AxisTree
  | leaf (a : Arc)
  | pair (a : Arc) (l r : AxisTree)

def AxisTree.root : AxisTree → Arc
  | .leaf v | .pair v _ _ => v

def AxisTree.lower : AxisTree → AxisTree
  | .leaf v => .leaf v
  | .pair _ l _ => l

def AxisTree.upper : AxisTree → AxisTree
  | .leaf v => .leaf v
  | .pair _ _ r => r

def grow : ℕ → ℤ → ℤ → AxisTree
  | 0,a,b => .leaf (arc a b)
  | n+1,a,b =>
    let j := (a+b)/2
    .pair (arc a b) (grow n a j) (grow n j b)

@[simp] theorem grow_root (n : ℕ) (a b : ℤ) : (grow n a b).root = arc a b := by
  cases n <;> rfl

def tests (U : Focus) (x y : Arc) :=
  divides (projection U.a.axis x y) || divides (projection U.b.axis x y)

theorem tests_eq (U : Focus) (E : Edges) :
    tests U (arc E.a E.b) (arc E.c E.d) = mixed U E := rfl

def fold (J : Guide) (U : Focus) : ℕ → AxisTree → AxisTree → Fast.Four Summary
  | 0,x,y => joined J U x.root y.root
  | n+1,x,y =>
    if tests U x.root y.root then
      pairGroup
        (pairGroup (fold J U n x.lower y.lower) (fold J U n x.lower y.upper))
        (pairGroup (fold J U n x.upper y.lower) (fold J U n x.upper y.upper))
    else joined J U x.root y.root

theorem fold_eq (J : Guide) (U : Focus) (i : Fin 13) (n : ℕ) (E : Edges) :
    fold J U n (grow n E.a E.b) (grow n E.c E.d) = grid J U i n E := by
  induction n generalizing E with
  | zero =>
    rw [fold,grow_root,grow_root,joined_eq J U i,grid]
  | succ n ih =>
    rw [fold,grow_root,grow_root,tests_eq,joined_eq J U i,grid]
    split
    · exact congrArg₂ pairGroup
        (congrArg₂ pairGroup (ih ((E.lower true).lower false)) (ih ((E.lower true).upper false)))
        (congrArg₂ pairGroup (ih ((E.upper true).lower false)) (ih ((E.upper true).upper false)))
    · rfl

end Shelf

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
