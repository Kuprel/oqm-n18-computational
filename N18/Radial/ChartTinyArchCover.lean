import N18.Radial.ChartTinyArchRate

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Region
variable {S : Region} {d : Table → ℝ} {B : Block}

theorem Good.limit_le (h : S.Good d B) (p : Values) : B.limit p ≤ B.frac := by
  unfold Block.limit
  dsimp only
  split
  · exact h.frac.1.le
  split
  · exact min_le_left _ _
  exact le_rfl

theorem Good.limit (h : S.Good d B) {p : Values} {x : Table}
    (hx : x ∈ S.cut B.frac) (ht : d x ≤ bill mark (vector p) x) :
    x ∈ S.cut (B.limit p) := by
  have hs := incl h.frac'.2 hx
  have v := (h.ask x hs).trans (ht.trans (h.price p x hs))
  have hl : (B.low:ℝ) ≤ B.e.upper p :=
    (line_pos le_rfl (Rat.cast_le.mpr h.high) ⟨hs.2.1.le,hs.2.2⟩).trans v
  refine ⟨hx.1,hx.2.1,?_⟩
  rw [Block.limit,if_neg (not_lt.mpr (Rat.cast_le.mp hl))]
  split
  · next he =>
    rw [Rat.cast_min,Rat.cast_div,Rat.cast_sub,Rat.cast_sub]
    refine le_min hx.2.2 ((le_div_iff₀ (sub_pos.mpr (Rat.cast_lt.mpr he))).mpr ?_)
    unfold line at v
    linarith only [v]
  exact hx.2.2

theorem Good.shorten (h : S.Good d B) {p : Values} (hv : 0 < B.limit p) :
    S.Good d { B with frac := B.limit p } :=
  ⟨h.low,h.high,⟨hv,(h.limit_le p).trans h.frac.2⟩,h.cap,h.ask,h.price,h.lift⟩

end Region

/-- A certificate is a list of blocks. Each block retains its scalar
data, and the corresponding domain is needed only in the proof. -/
inductive Cover (d : Table → ℝ) : Set Table → List Block → Prop
  | nil {D} (h : D ⊆ ∅) : Cover d D []
  | cons {D E S B bs} (g : Region.Good S d B) (l : Cover d E bs)
      (h : D ⊆ S.cut B.frac ∪ E) : Cover d D (B::bs)

namespace Cover
variable {d : Table → ℝ} {D E : Set Table} {bs cs : List Block}

theorem restrict (h : Cover d D bs) (le : E ⊆ D) : Cover d E bs := by
  cases h with
  | nil g => exact nil (le.trans g)
  | cons g k f => exact cons g k (le.trans f)

theorem union (h : Cover d D bs) (g : Cover d E cs) : Cover d (D ∪ E) (bs ++ cs) := by
  induction h with
  | nil q =>
    exact g.restrict (by rintro x (hx|hx); exact (q hx).elim; exact hx)
  | cons u v z ih =>
    refine cons u ih ?_
    rintro x (hx|hx)
    · rcases z hx with hx|hx
      · exact Or.inl hx
      exact Or.inr (Or.inl hx)
    exact Or.inr (Or.inr hx)

theorem nonneg (h : Cover d D bs) (x : Table) (hx : x ∈ D) : 0 ≤ d x := by
  induction h with
  | nil q => exact (q hx).elim
  | cons g _ q ih => exact (q hx).elim g.nonneg ih

theorem trimmed (h : Cover d D bs) (p : Values) :
    Cover d {x ∈ D | d x ≤ bill mark (vector p) x} (sift bs p) := by
  induction h with
  | nil q => exact nil fun _ hx => q hx.1
  | @cons D E S B bs g l f ih =>
    rw [sift,List.filterMap_cons,Block.trim]
    by_cases v : 0 < B.limit p
    · rw [if_pos v]
      refine cons (g.shorten v) ih ?_
      intro x hx
      rcases f hx.1 with k|k
      · exact Or.inl (g.limit k hx.2)
      exact Or.inr ⟨k,hx.2⟩
    · rw [if_neg v]
      refine ih.restrict ?_
      intro x hx
      rcases f hx.1 with k|k
      · have u : (0:ℝ) < B.limit p := (g.limit k hx.2).2.1.trans_le (g.limit k hx.2).2.2
        exact (v (by exact_mod_cast u)).elim
      exact ⟨k,hx.2⟩

end Cover

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
