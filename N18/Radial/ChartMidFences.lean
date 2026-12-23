import N18.Radial.ChartMidBoard
import N18.Radial.ChartMidPool

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open N18.Radial.Fast (cache at4 save4 keep)

namespace Shelf

abbrev Fences (G : Layout) := Fast.Family (fun i : Fin 13 =>
  Fast.Four (Pool.Nets (G.rows i) G.cols (Fast.Cache 8 ℤ)))

def fences (G : Layout) : Fences G :=
  let y := cache fun k : Fin (G.cols+1) => circular (Quilt.phi G k.val)
  keep fun i =>
    let x := cache fun j : Fin (G.rows i+1) => circular (Quilt.alpha G i j.val)
    let r := guide labels i
    save4 fun s => Pool.corners (at4 r s) x y

variable {G : Layout}

def limitsGrid (V : Fences G) (i : Fin 13) (s : Fast.Pair) (R : Terms) :=
  Pool.sweep R.rows (at4 (V.get i) s)

def visit (X : Quilt.Boxes G) (i : Fin 13) (s : Fast.Pair)
    (j : Fin (G.rows i)) (k : Fin G.cols) := at4 (Quilt.cell X i j k).panes s

theorem support_eq (A : Affine) (x : Fast.Cache 8 ℤ) (f : Bool) :
    (Pool.support A x).read f = A.support x.get f := rfl

theorem limit_eq_cell (w : Site) (n : ℕ) (i : Fin 13) (s : Fast.Pair) (R : Terms)
    (j : Fin (G.rows i)) (k : Fin G.cols) (f : Bool) :
    Pool.limit (limitsGrid (fences G) i s R) j k f =
      (visit (Quilt.sheet G w n) i s j k).limit R f := by
  simp only [Pool.limit,limitsGrid,Pool.sweep,fences,Fast.keep_ok,Fast.save4_ok,
    Fast.cache_ok,Pool.corners,guide,steps_eq,support_eq,visit,Quilt.sheet,Quilt.cell,
    Quilt.prepare,Packet.limit,Strip.packet,MidCalc.panel,Quilt.edges,corners]
  rfl

theorem charge_eq_cell (w : Site) (n : ℕ) (i : Fin 13) (s : Fast.Pair) (R : Terms)
    (j : Fin (G.rows i)) (k : Fin G.cols) (m : ℤ) :
    Pool.put (limitsGrid (fences G) i s R) j k
      (visit (Quilt.sheet G w n) i s j k) R m =
      Quilt.charge (visit (Quilt.sheet G w n) i s j k) R m := by
  simp only [Pool.put,Pool.price,limit_eq_cell w n,Quilt.charge,Packet.price,Packet.top]

end Shelf

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
