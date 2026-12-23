import N18.Radial.ChartTinyGrid
import N18.Radial.ChartTinyNativeGrid
import N18.Radial.ChartFastCatalog

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole.Native

theorem stash_eq {n : ℕ} {α : Type} (f : Fin n → α) :
    (TinyNative.stash f).val = f := by
  ext i
  simp [TinyNative.stash]

theorem cache_eq {α : Type} (f : Axis → α) :
    (TinyNative.cache f).val = f := by
  funext ⟨i,b,j⟩
  cases b <;> simp [TinyNative.cache,stash_eq]

theorem total_eq (f : Vector) : TinyNative.total f = ∑ i, f i := by
  have h (n : ℕ) (g : Fin n → ℚ) : ((List.finRange n).map g).sum = ∑ i, g i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map,
        Fin.sum_univ_succ,ih]
      rfl
  exact h 22 f

theorem bySlot_eq (f : Slot → ℚ) : TinyNative.bySlot f = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp [TinyNative.bySlot,Fin.sum_univ_succ]

theorem sum_eq (f : Axis → ℚ) : TinyNative.sum f = ∑ j, f j := by
  simp only [TinyNative.sum,total_eq,bySlot_eq,Fintype.sum_prod_type]

theorem best_eq (f : Slot → ℚ) : TinyNative.best f = largest f := by
  apply le_antisymm
  · simp only [TinyNative.best,max_le_iff]
    exact ⟨⟨le_largest f _,le_largest f _,le_largest f _⟩,
      le_largest f _,le_largest f _,le_largest f _⟩
  rw [largest,Finset.sup'_le_iff]
  rintro ⟨b,i⟩ _
  cases b <;> fin_cases i <;> simp [TinyNative.best]

theorem dot_eq (v p : Vector) : TinyNative.dot v p = dot v p := by
  rw [TinyNative.dot,total_eq]
  rfl

theorem weight_eq (i : Slot) : TinyNative.weight i = weight i := rfl

end Pole.Native

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
