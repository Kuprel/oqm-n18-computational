import N18.Radial.ChartMidStoredFold
import N18.Radial.ChartMidSector

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open N18.Radial.Fast (save2 save2_ok)
open Shelf (Arc toSpan)

namespace Radii

def edge (x : Arc) : Sector.Edge := ⟨x.a,x.b,x.left,x.right⟩
def field (s : Sector.Window) : Shelf.Field := ⟨s.first,s.size⟩

theorem tests_eq (U : Focus) (x y : Arc) :
    Sector.tests U.a.axis U.b.axis (edge x) (edge y) = Shelf.tests U x y := rfl

theorem projection_eq (A : MidCalc.Axis) (x y : Arc) :
    toSpan (Sector.projected A (edge x) (edge y)) = Shelf.projection A x y := rfl

theorem search_eq (p : ℕ → Bool) (n a b : ℕ) :
    Sector.search p n a b = bisect p n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Sector.search,bisect,ih]

theorem range_eq (R : Raster) (I : Peak) :
    field (Sector.range R I) = Shelf.sectionRange R (toSpan I) := by
  simp only [field,Sector.range,search_eq]
  rfl

theorem fields_eq (R : Raster) (x y : Arc) :
    save2 (fun a => field ((Sector.fields R (edge x) (edge y)).get a)) =
      Shelf.limitsFor R x y := by
  simp only [Sector.fields,Shelf.limitsFor,Shelf.projectionPair,save2_ok,range_eq,projection_eq]

theorem settle_eq (R : Raster) (x : Arc) (D : Fast.Two Sector.Window)
    (p : Fast.Pair) (c : Choice) :
    toSpan (Sector.settle R (edge x) D p c) =
      Shelf.limits R x (save2 fun a => field (D.get a)) p c := by
  simp only [Sector.settle,Shelf.limits,save2_ok]
  split_ifs <;> rfl

theorem limits_eq (R : Raster) (x y : Arc) (p : Fast.Pair) (c : Choice) :
    toSpan (Sector.settle R (edge x) (Sector.fields R (edge x) (edge y)) p c) =
      Shelf.limits R x (Shelf.limitsFor R x y) p c := by
  rw [settle_eq,fields_eq]

theorem admissible_eq (a : ℤ) (G : Matrix9) :
    Sector.admissible a G = inRange a G := by
  apply Bool.eq_iff_iff.mpr
  simp only [Sector.admissible,inRange,decide_eq_true_eq,abs_le]

end Radii

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
