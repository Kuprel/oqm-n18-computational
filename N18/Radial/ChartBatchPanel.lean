import N18.Radial.ChartBatchPoint

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


open Fixed.Series (Stride Formula endpoint stride limits stride_ok)
open Chart.Series (Block Cell Range edges Through)
open N18.Interpolation.LabelLaw.Ball.Offers (Patch highPairs outerPairs)
open Mesh (rad)


variable {P : Profile} {q : Ball.Data} {d : ℚ} {ps : List Patch} {A : ℕ → ArrayK}
    {F : Formula} {B : Block} {u : Cell} {s r : ℕ}
    (v : limits B = true) (hu : Range u B) (hs : 0 < s)
    (hq : Box.Matches q P) (hd : (d:ℝ) ∈ Ioc (0:ℝ) 1)
    (ha : ∀ c, Pay.Matrix (A c) (rad c/d) ps)
    (hf : F.Holds u q d ps)
include v hu hs hq hd ha hf

theorem below_ok (hc : rad u.bias.2 ≤ d) (g : Balance.Covers (Box.source u) q d ps)
    (h : All B (Below F (stride B) A s r)) :
    (u.panel P d).LowerTest ps (rad r) := by
  have e (j : Box.Pair) : ∃ Q : Quote,
      Q.bottom (design s) (F.under (stride B) (design s) u Balance.floorWord j)
        (A (endpoint u.bias j.1)) r = true :=
    h.corners hu j
  choose Q w using e
  let O := fun j => (Q j).offer (design s) (F.under (stride B) (design s) u Balance.floorWord j)
  exact g.bottom hq hd (stride_ok v hu) hc hf hs O A r ha
    (fun j => ((Q j).bottom_ok _ _ _ _ (w j)).1)
    (fun j => ((Q j).bottom_ok _ _ _ _ (w j)).2) (fun _ _ => le_rfl)

theorem above_ok {l : ℕ} (h : All B (Above F (stride B) A s l r)) :
    (u.panel P d).UpperTest ps (rad l) (rad r) := by
  have e (j : Box.Pair) : ∃ Q : Quote,
      Q.top (design s) (F.over (stride B) (design s) u j)
        (A (endpoint u.bias j.1)) r s l = true :=
    h.corners hu j
  choose Q w using e
  let O := fun j => (Q j).offer (design s) (F.over (stride B) (design s) u j)
  exact hf.top (stride_ok v hu) hq hd.1.ne' hs O A r ha
    (fun j => ((Q j).top_ok _ _ _ _ _ _ (w j)).1) l (fun j => (Q j).gamma)
    (fun j => ((Q j).top_ok _ _ _ _ _ _ (w j)).2) (fun _ _ => le_rfl)

end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
