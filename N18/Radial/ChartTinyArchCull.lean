import N18.Radial.ChartTinyArchOmit
import N18.Radial.ChartTinyDeltaCull

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


theorem rounded (x : ℚ) : x ≤ raised x := by
  rw [raised,toQ,le_div_iff₀ scale_rat,Int.cast_neg,neg_mul]
  exact le_neg.mpr (Int.floor_le _)

theorem round_ge (p : Values) (i : Axis) : vector p i ≤ vector (roundValues p) i := by
  rw [roundValues,vector_create,entry_face]
  exact Rat.cast_le.mpr (rounded _)

variable {d : Table → ℝ} {D : Set Table} {S : Region} {B : Block} {p : Values}
    {bs : List Block}

theorem Region.Good.cull (g : S.Good d B) (h : 0 < B.near p) :
    S.Good d {B with frac := B.near p} :=
  ⟨g.low,g.high,⟨h,(min_le_left ..).trans g.frac.2⟩,g.cap,g.ask,g.price,g.lift⟩

theorem Region.Good.near (g : S.Good d B) {x : Table}
    (hx : x ∈ S.cut B.frac) (ht : d x ≤ bill mark (vector p) x) :
    x ∈ S.cut (B.near p) := by
  have hh := g.limit hx ht
  refine ⟨hx.1,hx.2.1,?_⟩
  rw [Block.near,Rat.cast_min]
  exact le_min hx.2.2 (hh.2.2.trans (Rat.cast_le.mpr (rounded _)))

theorem Cover.culled (h : Cover d D bs) (p : Values) :
    Cover d {x ∈ D | d x ≤ bill mark (vector p) x} (cull p bs) := by
  induction h with
  | nil q => exact nil fun _ hx => q hx.1
  | @cons D E S B bs g l f ih =>
    rw [cull,List.filterMap_cons,Block.shorten]
    by_cases v : 0 < B.near p
    · rw [if_pos v]
      refine cons (g.cull v) ih ?_
      intro x hx
      rcases f hx.1 with k|k
      · exact Or.inl (g.near k hx.2)
      exact Or.inr ⟨k,hx.2⟩
    · rw [if_neg v]
      refine ih.restrict ?_
      intro x hx
      rcases f hx.1 with k|k
      · have u : (0:ℝ) < B.near p := (g.near k hx.2).2.1.trans_le (g.near k hx.2).2.2
        exact (v (by exact_mod_cast u)).elim
      exact ⟨k,hx.2⟩

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
