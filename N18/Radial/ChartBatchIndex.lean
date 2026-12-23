import N18.Radial.ChartBatchAtom

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Batch
open Phase Fixed Chart.Lattice Pay Bank Finset


def slotIndex (s : Slot) : ℕ := (if s.1 then 0 else 3) + s.2.val

def axisIndex (a : Axis) : ℕ := a.1.val*6 + slotIndex a.2

def indexOf {n : ℕ} (r : Fin n) (a : Axis) := r.val*132 + axisIndex a

theorem slot_lt (s : Slot) : slotIndex s < 6 := by
  rcases s with ⟨b,j⟩
  cases b <;> simp only [slotIndex,Bool.false_eq_true,if_true,if_false] <;> omega

theorem axis_lt (a : Axis) : axisIndex a < 132 := by
  have := slot_lt a.2
  rw [axisIndex]
  omega

theorem slot_inj : ∀ s t : Slot, slotIndex s = slotIndex t → s = t := by decide +kernel

theorem axis_inj (a b : Axis) (e : axisIndex a = axisIndex b) : a = b := by
  have := slot_lt a.2
  have := slot_lt b.2
  rw [axisIndex,axisIndex] at e
  exact Prod.ext (Fin.ext (by omega)) (slot_inj _ _ (by omega))

theorem index_eq {n : ℕ} (k l : Fin n) (a b : Axis) :
    indexOf k a = indexOf l b ↔ k = l ∧ a = b := by
  constructor
  · intro h
    have := axis_lt a
    have := axis_lt b
    rw [indexOf,indexOf] at h
    exact ⟨Fin.ext (by omega),axis_inj _ _ (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end Chart.Batch
end
end N18.Interpolation.LabelLaw.Ball
