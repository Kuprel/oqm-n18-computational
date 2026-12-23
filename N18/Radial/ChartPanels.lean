import N18.Radial.ChartOffer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

open Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable {s : ℕ} (hs : 0 < s) (O : Box.Pair → Offer (design s)) (P : Panel)
    (A : Box.Pair → ArrayK) (ps : List Patch) (u : ℕ)
    (h : ∀ j, Matrix (A j) (P.vertexRate j) ps)
    (hc : ∀ j, (O j).ready (A j) u)

include hs h hc

theorem bottom (hv : ∀ j, (O j).enough)
    (hx : ∀ i, Box.Lower (Box.function (design s).grid (P.excess ps) i)
      ((design s).corner (fun j => (O j).atSite) i)) :
    P.LowerTest ps (Mesh.rad u) :=
  (design s).lower (h (false,false)).valid
    (fun i => Lattice.resolution hs (Fixed.Circle.span_ok (tick_ok i.val) (tick_ok (i.val+1))))
    (fun j => (O j).atSite)
    (fun j => (O j).under u (h j) (hc j) (hv j)) hx

theorem top (l : ℕ) (g : Box.Pair → ℕ) (hv : ∀ j, (O j).tested s l (g j))
    (hx : ∀ i, Box.Upper (Box.function (design s).grid P.surface i)
      ((design s).corner (fun j => (O j).atSite) i)) :
    P.UpperTest ps (Mesh.rad l) (Mesh.rad u) :=
  (design s).upper (h (false,false)).valid
    (fun i => Lattice.resolution hs (Fixed.Circle.span_ok (tick_ok i.val) (tick_ok (i.val+1))))
    (fun j => (O j).atSite) (by rw [sub_add_cancel])
    (fun j => (O j).over u (h j) (hc j) (hv j)) hx

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
