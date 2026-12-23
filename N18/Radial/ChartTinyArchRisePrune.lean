import N18.Radial.ChartTinyArchRiseBase

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Rise
open Quick Fleet
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {q : ℚ} {d : Table → ℝ} {S : Region} {D : Set Table} {bs : List Clip} {b : Clip} {p : Prices}
theorem frac_pos (g : S.Good d (raiseBy q b.decode)) : 0 < b.f :=
  rat_strict.lt_iff_lt.mp (rat_zero.trans_lt g.frac.1)

theorem selected (g : S.Good d (raiseBy q b.decode)) (h : CorrectClip b)
    {x : Table} (hx : x ∈ S.cut b.decode.frac) (ht : d x ≤ bill mark (vector (labels p)) x) :
    x ∈ S.cut (rat (b.cut p)) := by
  have hv := Region.incl g.frac'.2 hx
  have hm := (g.ask x hv).trans (ht.trans ((g.price _ x hv).trans (Rat.cast_le.mpr (h.bound p))))
  have h₁ : rat b.l ≤ b.decode.low := by rw [h.low]; exact down_le _
  have h₂ : rat b.u ≤ b.decode.high := by rw [h.high]; exact down_le _
  have hy : S.param x ∈ Icc 0 1 := ⟨hv.2.1.le,hv.2.2⟩
  have he := (line_pos (Rat.cast_le.mpr h₁) (Rat.cast_le.mpr (h₁.trans g.high)) hy).trans hm
  refine ⟨hx.1,hx.2.1,cut_ok hx.2 (rat_strict.le_iff_le.mp (Rat.cast_le.mp he)) ?_⟩
  exact (line_le hy (Rat.cast_le.mpr h₁) (Rat.cast_le.mpr h₂)).trans hm

theorem selected_good (g : S.Good d (raiseBy q b.decode)) (h : 0 < b.cut p) :
    S.Good d (raiseBy q ({b with f := b.cut p}:Clip).decode) :=
  ⟨g.low,g.high,⟨rat_zero.symm.trans_lt (rat_strict h),
    (rat_mono (cut_le _ _ _ (frac_pos g).le)).trans g.frac.2⟩,g.cap,g.ask,g.price,g.lift⟩

theorem pruned (h : Cover d D (lengthen q (bs.map Clip.decode))) (g : Sound bs) (p : Prices) :
    Cover d {x ∈ D | d x ≤ bill mark (vector (labels p)) x}
      (lengthen q ((Quick.prune p bs).map Clip.decode)) := by
  induction bs generalizing D with
  | nil =>
    rw [List.map_nil] at h
    change Cover d D [] at h
    cases h with
    | nil q => exact Cover.nil fun _ hx => q hx.1
  | cons b bs ih =>
    have h₁ := g b (List.mem_cons_self ..)
    have h₂ : Sound bs := fun _ hx => g _ (List.mem_cons_of_mem _ hx)
    change Cover d D (raiseBy q b.decode :: lengthen q (bs.map Clip.decode)) at h
    cases h with
    | cons u v f =>
      have t := ih v h₂
      rw [Quick.prune,List.filterMap_cons,Clip.cull]
      by_cases e : 0 < b.cut p
      · rw [if_pos e]
        refine Cover.cons (selected_good u e) t ?_
        intro x hx
        rcases f hx.1 with k|k
        · exact Or.inl (selected u h₁ k hx.2)
        exact Or.inr ⟨k,hx.2⟩
      · rw [if_neg e]
        refine t.restrict ?_
        intro x hx
        rcases f hx.1 with k|k
        · have m := selected u h₁ k hx.2
          have hp : (0:ℝ) < rat (b.cut p) := m.2.1.trans_le m.2.2
          exact (e (rat_strict.lt_iff_lt.mp (rat_zero.trans_lt (Rat.cast_pos.mp hp)))).elim
        exact ⟨k,hx.2⟩

end Rise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
