import N18.Radial.ChartFirstAnisoCache
import N18.Radial.ChartFirstAnisoBox
import N18.Radial.ChartFirstMotionProof

namespace N18.Radial.Fast.Refine.Panel

theorem merge_eq {r : Fin 13 → ℕ} {k : ℕ} (D : Board r k) (I : Input) (J : Edges.Store)
    (b : Bool → Word) (x y : Word) :
    merge (line D I J b x) (line D I J b y) =
      Rectangle.lower D I J b (fun t => if t then y else x) := by
  unfold merge Rectangle.lower
  apply congrArg Rectangle.merge
  apply congrArg save4
  funext e
  cases e with
  | mk c t =>
    cases t <;> simp only [line,save2_ok,ShortProduct.Sparse.field_eq,
      Bool.false_eq_true,if_false,if_true]

end N18.Radial.Fast.Refine.Panel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Anisotropic
open Mesh Chart.Lattice Fast.Refine Chart.North

variable (L : Layout) (B : Chart.Series.Block)

def input :=
  let S := Fixed.Series.stride B
  Fast.Input.mk (Fast.quick Batch.outerEngine B) (Fast.cache fun i => Fast.encodeSizes (S.sizes L i))

theorem input_eq : input L B =
    Fast.data L (Batch.outerEngine.formula B) (Fixed.Series.stride B) := by
  simp only [input,Fast.quick_ok,Fast.gathered_ok,Fast.data]

def code (k : ℕ) := Fast.Word.encode (Pay.ratio k)

def edge (b : Chart.Series.Side) (a : Bool) := code (Fixed.Series.endpoint b a)

def corner (D : Fast.Board (Fast.numRows L) (Fast.numCols L)) (I : Fast.Input)
    (J : Fast.Edges.Store) (b : Chart.Series.Side) (t : ℕ) :=
  Panel.line D I J (edge b) (code t)

def cached (b : Chart.Series.Side) (t : ℕ) :=
  let D := Fast.PriceRows.Layout.board L
  let I := input L B
  let J := Fast.Edges.load (I.sweeps.get 0).source
  corner L D I J b t

def sheet (u : Chart.Series.Cell) : Base.Data L :=
  Panel.merge (cached L B u.bias u.tilt.1) (cached L B u.bias u.tilt.2)

theorem sheet_eq (u : Chart.Series.Cell) :
    sheet L B u = North.compute L (Batch.outerEngine.formula B) (Fixed.Series.stride B) u := by
  simp only [sheet,cached,corner,Panel.merge_eq,Fast.PriceRows.Layout.board_eq,Fast.fresh_ok,
    input_eq,North.compute]
  unfold edge code Fixed.Series.endpoint
  apply congrArg (Fast.Refine.Rectangle.lower _ _ _ _)
  funext i
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true]

theorem book_eq {n : ℕ} (X : Base.Data L) (H : Fast.Cache 13 Fast.Word)
    (depth : ℕ) (V : Fast.Sheet (n+1)) :
    Panel.book (r:=L.rows) (c:=L.cols) (Fast.PriceRows.Layout.board L)
      (Base.vertical L) X H depth V =
    (Base.prepare L X 0 false depth).collectFloor H V := by
  simp only [Panel.book,Fast.PriceRows.Layout.board_eq,Fast.fresh_ok,Base.prepare]
  rfl

end Chart.First.Anisotropic
end
end N18.Interpolation.LabelLaw.Ball
