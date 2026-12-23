import N18.Radial.ChartMidFences

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open Shelf

namespace Tape

variable {G : Layout} {t : ℕ}

def sectionCost (V : Fences G) (X : Quilt.Boxes G) (m : Quilt.Marks G)
    (dual : Bool) (B : Block 88 (t+1)) (s : Fast.Pair) (i : Fin 13) :=
  let L := layer i s
  let T := L.terms dual B
  let C := limitsGrid V i s T
  let U := Book.collect fun j =>
    Book.collect fun k => Pool.put C j k (visit X i s j k) T (m i j k s)
  Ledger.scatter L.embed U

def due (V : Fences G) (X : Quilt.Boxes G) (m : Quilt.Marks G)
    (dual : Bool) (B : Block 88 (t+1)) (s : Fast.Pair) :=
  Book.collect (sectionCost V X m dual B s)

theorem sectionCost_eq (w : Site) (n : ℕ) (m : Quilt.Marks G)
    (dual : Bool) (B : Block 88 (t+1)) (s : Fast.Pair) :
    sectionCost (fences G) (Quilt.sheet G w n) m dual B s =
      Quilt.sectionCost (Quilt.sheet G w n) m dual B s := by
  funext i
  simp only [sectionCost,charge_eq_cell w n,Quilt.sectionCost]
  rfl

theorem due_eq (w : Site) (n : ℕ) (m : Quilt.Marks G)
    (dual : Bool) (B : Block 88 (t+1)) :
    due (fences G) (Quilt.sheet G w n) m dual B = Quilt.due (Quilt.sheet G w n) m dual B := by
  funext s
  rw [due,sectionCost_eq,Quilt.due]

end Tape

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
