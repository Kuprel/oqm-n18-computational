import N18.Radial.ChartCostInc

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


namespace Formula

variable (L : Layout) {u : Chart.Series.Cell} {F : Formula} {S : Stride}
    {q : Ball.Data} {d : ℚ} {ps : List Patch} {P : Profile}
    (b : F.Holds u q d ps) (w : S.Holds u) (hq : Matches q P) (hd : (d:ℝ) ≠ 0)
    (O : Pair → Pay.Offer L) (v : L.Cells)

include b w hq hd

theorem Holds.upper (hm : ∀ j p, F.over S L u j p ≤ (O j).demand p) :
    Upper (function L.grid (u.panel P d).surface v)
      (L.corner (fun j => (O j).atSite) v) := by
  apply Patchwork.upper_cost L u v hq hd w.hb (b.bounds L v w) (b.values L v w)
    (m:=fun k => (O k.1).demand (L.location v k.2.1 k.2.2))
  exact fun k => hm k.1 (L.location v k.2.1 k.2.2)

theorem Holds.lower (hp : ps.all matchPair = true) {δ : Pair → ℤ}
    (hf : ∀ x ∈ cube Pair, real (δ v.1) ≤ (Patchwork.I L u v d ps).val x -
      Jet.demand (Patchwork.F L u v q d) x)
    (hm : ∀ j p, (O j).demand p ≤ F.under S L u δ j p) :
    Lower (function L.grid ((u.panel P d).excess ps) v)
      (L.corner (fun j => (O j).atSite) v) := by
  apply Patchwork.lower_cost L u v hq hd w.hb (b.bounds L v w) (b.values L v w)
    hp (b.incBounds L v w) (b.incValues L v w) hf
    (m:=fun k => (O k.1).demand (L.location v k.2.1 k.2.2))
  exact fun k => hm k.1 (L.location v k.2.1 k.2.2)

end Formula
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
