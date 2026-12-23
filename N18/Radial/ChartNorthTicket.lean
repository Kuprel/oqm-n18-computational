import N18.Radial.ChartNorthSites

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.North
open Box Fixed Fixed.Series Mesh Chart.Lattice First


variable {u : Chart.Series.Cell} {F : Formula} {S : Stride} {p t : ℝ}
    {s n depth : ℕ} {H : Fast.Cache 13 Fast.Word}
    {X : Base.Data (design s)} {V : Fast.Sheet (n+1)}

theorem bias_between {c : ℝ} (h : Chart.Series.Place u c t) (w : S.Holds u) :
    c ∈ Icc (rad u.bias.1) (rad u.bias.2) := by
  obtain ⟨_,x,y,hx,_,rfl,_⟩ := h
  exact ⟨(blend_repeat _ _).symm.le.trans (blend_mono hx le_rfl w.hc),
    (blend_mono hx w.hc le_rfl).trans (blend_repeat _ _).le⟩

theorem outer_ticket (hp : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (place : Chart.Series.Place u (bias p) t)
    (f : F.Holds u Records.outer (7/100) Offers.outerPairs) (w : S.Holds u)
    (hs : 0 < s) (hx : Base.read (design s) X = boxAt F S (design s) u)
    (he : ∀ i, (H.get i).interval.Holds (157/100*rad u.bias.1))
    (hv : verify X H V (outerRates u.bias.1 u.bias.2) depth = true) :
    Ticket Offers.outerPairs (bias p/(7/100)) (surface wide (7/100) (bias p) t) := by
  have hc := bias_between place w
  refine ⟨s,n,depth,(fun _ => 157/100*rad u.bias.1),H,X,V,_,hs,outerRates_ok hc,?_,
    outer_ground hp.1 hp.2 ht hc.1,?_,he,hv⟩
  · obtain ⟨x,y,ax,ay,_,eq⟩ := place.applies ht wide (((7/100 : ℚ)) : ℝ)
    norm_num at eq
    rw [hx,← eq]
    have j := box_lower (L:=design s) wide_match (by norm_num) f w ax ay
    norm_num at j
    exact j
  · intro i
    unfold rad
    positivity

end Chart.North
end
end N18.Interpolation.LabelLaw.Ball
