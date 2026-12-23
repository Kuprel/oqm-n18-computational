import N18.Radial.ChartPerVertex

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


variable {f : Point → ℝ} {U : Four → Hessian} {r m : Four → ℝ} {δ : ℝ}

/-- The small allowance can be used at a vertex that certifies enough room
above the floor throughout its entire cell. -/
def guarded (d a w δ : ℝ) (V : Hessian) :=
  (δ + small V ≤ d-a ∧ w ≤ max δ (d-small V)) ∨ w ≤ max δ (d-large V)

theorem guarded.low {d a w : ℝ} {V : Hessian} (h : guarded d a w δ V)
    (hn : ∀ i j, 0 ≤ V i j) : w ≤ max δ (d-small V) := by
  rcases h with h|h
  · exact h.2
  · exact h.trans (max_le_max le_rfl (sub_le_sub_left (small_le_large hn) _))

theorem Branch.lower (hf : Branch (-f) (bounded U r)) (hn : valid U)
    (hδ : ∀ z ∈ cube Pair, δ ≤ f z)
    (hm : ∀ k, guarded (f (vertex k)) (r k) (m k) δ (U k)) : Lower f m := by
  by_cases h : ∃ k, δ + small (U k) ≤ f (vertex k)-r k
  · obtain ⟨k,hk⟩ := h
    have a : Branch (-f) (vertical U) :=
      hf.mono fun _ h l x hx i => (h.1 l x hx).1 i
    apply use_small (δ := δ) (a.vertical_diag hn)
    · intro j
      rw [← small_unfold]
      linarith only [small_mono (common_le U k),hk,hf.room k j]
    · intro j
      rw [← small_unfold]
      exact ((hm j).low (hn j)).trans (max_le_max le_rfl
        (sub_le_sub_left (small_mono (common_le U j)) _))
  · refine Or.inr ⟨_,δ,hδ,charge_nonneg hn.common_nn,hf.bent,?_⟩
    intro j
    have k := (hm j).resolve_left (fun e => h ⟨j,e.1⟩)
    exact k.trans (max_le_max le_rfl (sub_le_sub_left (large_mono (common_le U j)) _))

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
