import N18.Radial.ChartTinyArchSelected

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

variable {D : Set Table} {d : Table → ℝ} {bs : List Clip}

theorem Sound.prune (g : Sound bs) (p : Prices) : Sound (Quick.prune p bs) := by
  intro b hb
  obtain ⟨y,hy,hv⟩ := List.mem_filterMap.mp hb
  rw [Clip.cull] at hv
  split at hv
  · rw [← Option.some.inj hv]
    exact (g _ hy).change _
  contradiction

theorem pruned (h : Cover d D (bs.map Clip.decode)) (g : Sound bs) (p : Prices) :
    Cover d {x ∈ D | d x ≤ bill mark (vector (labels p)) x}
      ((Quick.prune p bs).map Clip.decode) := by
  induction bs generalizing D with
  | nil =>
    cases h with
    | nil q => exact Cover.nil fun _ hx => q hx.1
  | cons b bs ih =>
    have h₁ := g b (List.mem_cons_self ..)
    have h₂ : Sound bs := fun _ hx => g _ (List.mem_cons_of_mem _ hx)
    rw [List.map_cons] at h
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

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
