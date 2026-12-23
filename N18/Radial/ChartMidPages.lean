import N18.Radial.ChartMidInvoice
import N18.Radial.ChartMidBatchRoute

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)
open N18.Radial.Fast (cache keep save4 at4)

namespace Tape

variable {G : Layout} {t : ℕ}

abbrev Page (G : Layout) := Fast.Family (fun i : Fin 13 =>
  Fast.Four (Pool.Group (G.rows i) G.cols))

def rows (X : Quilt.Boxes G) : Page G :=
  keep fun i => save4 fun s => Pool.cards (Shelf.visit X i s)

def amounts (L : Strip) (dual : Bool) (B : Mat 88 (t+1)) :=
  let A := Pool.projected (cache L.slot) dual B
  Pool.controls A (cache fun i => cache fun j => index8 (i,j))
    (cache fun j => (frequency j:ℤ)^2)

theorem amounts_eq (L : Strip) (dual : Bool) (B : Mat 88 (t+1)) :
    amounts L dual B = L.terms dual (Mat.read B) := by
  simp only [amounts,Pool.projected,Pool.controls,Fast.cache_ok]
  rfl

def pageCost (V : Shelf.Fences G) (Y : Page G) (m : Quilt.Marks G)
    (dual : Bool) (B : Mat 88 (t+1)) (s : Fast.Pair) :=
  Pool.accumulate fun i =>
    let L := layer i s
    Pool.invoice (at4 (Y.get i) s) (at4 (V.get i) s) (amounts L dual B)
      (fun j k => m i j k s) L.embed

theorem page_eq (V : Shelf.Fences G) (X : Quilt.Boxes G) (m : Quilt.Marks G)
    (dual : Bool) (B : Mat 88 (t+1)) :
    pageCost V (rows X) m dual B = due V X m dual (Mat.read B) := by
  funext s
  simp only [pageCost,rows,amounts_eq,Fast.keep_ok,Fast.save4_ok,Pool.invoice,Pool.cards,Fast.cache_ok]
  rfl

end Tape

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
