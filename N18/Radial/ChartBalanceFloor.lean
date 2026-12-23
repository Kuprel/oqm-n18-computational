import N18.Radial.ChartBalancePoint

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Bank Chart.Lattice
open N18.Interpolation.LabelLaw.Ball.Offers (Patch lowPairs)


open Fixed.Series (Stride Formula)

theorem Covers.floor {u : Chart.Series.Cell} {q : Ball.Data} {d : ℚ} {ps : List Patch}
    (h : Covers (source u) q d ps) (hq : q.Signs) (hd : (d:ℝ) ∈ Ioc (0:ℝ) 1)
    {S : Stride} (w : S.Holds u) (hc : Mesh.rad u.bias.2 ≤ d)
    (L : Layout) (v : L.Cells) (y : Box.Point) (hy : y ∈ cube Box.Pair) :
    Fixed.real (floorWord v.1) ≤ (Patchwork.I L u v d ps).val y -
      Jet.demand (Patchwork.F L u v q d) y := by
  apply Covers.at_point (D:=zone L.grid u v) h hq hd (Zone.good _ w.hb)
    v.1.1 v.1.2 v.2.1.1 hy
  · have e := Mesh.between w.hc (show y (false,false) ∈ Icc (0:ℝ) 1 from ⟨hy.1 _,hy.2 _⟩)
    rw [Zone.c,Jet.affine_val]
    exact ⟨le_trans (show 0 ≤ Mesh.rad u.bias.1 by unfold Mesh.rad; positivity) e.1,e.2.trans hc⟩
  · exact inside _ _ _ (Patchwork.height L u v hy)

theorem Covers.bottom {u : Chart.Series.Cell} {q : Ball.Data} {d : ℚ} {ps : List Patch}
    {P : Profile} (h : Covers (source u) q d ps) (hq : Matches q P)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) 1) {S : Stride} (w : S.Holds u) (hc : Mesh.rad u.bias.2 ≤ d)
    {F : Formula} (f : F.Holds u q d ps)
    {s : ℕ} (hs : 0 < s) (O : Box.Pair → Pay.Offer (design s))
    (A : ℕ → Fixed.ArrayK) (r : ℕ)
    (ha : ∀ c, Pay.Matrix (A c) (Mesh.rad c/d) ps)
    (he : ∀ j, (O j).ready (A (Fixed.Series.endpoint u.bias j.1)) r)
    (hv : ∀ j, (O j).enough)
    (hm : ∀ j p, (O j).demand p ≤ F.under S (design s) u floorWord j p) :
    (u.panel P d).LowerTest ps (Mesh.rad r) :=
  f.bottom w hq hd.1.ne' hs O A r ha he hv (h.floor hq.choose hd w hc _) hm

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
