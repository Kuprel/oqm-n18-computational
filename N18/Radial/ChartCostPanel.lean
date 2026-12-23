import N18.Radial.ChartCostBoxes

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


open Chart.Lattice
open Mesh (rad)


open Bank
open N18.Interpolation.LabelLaw.Ball.Offers (Patch)


theorem rate_eq (u : Chart.Series.Cell) (P : Profile) (d : ℝ) (j : Pair) :
    (u.panel P d).vertexRate j = rad (endpoint u.bias j.1)/d := by
  rw [Panel.vertexRate,Chart.Series.Cell.ratio,Chart.Series.Cell.C,edge_value]

namespace Formula
variable {u : Chart.Series.Cell} {F : Formula} {S : Stride}
    {q : Ball.Data} {d : ℚ} {ps : List Patch} {P : Profile}
    (b : F.Holds u q d ps) (w : S.Holds u) (hq : Matches q P) (hd : (d:ℝ) ≠ 0)
    {s : ℕ} (hs : 0 < s) (O : Pair → Pay.Offer (design s))
    (A : ℕ → ArrayK) (r : ℕ)
    (ha : ∀ c, Pay.Matrix (A c) (rad c/d) ps)
    (hc : ∀ j, (O j).ready (A (endpoint u.bias j.1)) r)

include b w hq hd hs ha hc

theorem Holds.top (l : ℕ) (g : Pair → ℕ) (hv : ∀ j, (O j).tested s l (g j))
    (hm : ∀ j p, F.over S (design s) u j p ≤ (O j).demand p) :
    (u.panel P d).UpperTest ps (rad l) (rad r) := by
  apply Pay.top hs O _ (fun j => A (endpoint u.bias j.1)) _ r _ hc l g hv
  · intro v
    exact b.upper _ w hq hd O v hm
  · intro j
    rw [rate_eq]
    exact ha _

theorem Holds.bottom (hv : ∀ j, (O j).enough)
    {δ : Pair → ℤ} (hf : ∀ v : (design s).Cells, ∀ x ∈ cube Pair,
      real (δ v.1) ≤ (Patchwork.I (design s) u v d ps).val x -
        Jet.demand (Patchwork.F (design s) u v q d) x)
    (hm : ∀ j p, (O j).demand p ≤ F.under S (design s) u δ j p) :
    (u.panel P d).LowerTest ps (rad r) := by
  apply Pay.bottom hs O _ (fun j => A (endpoint u.bias j.1)) _ r _ hc hv
  · intro v
    exact b.lower _ w hq hd O v (ha 0).valid (hf v) hm
  · intro j
    rw [rate_eq]
    exact ha _

end Formula
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
