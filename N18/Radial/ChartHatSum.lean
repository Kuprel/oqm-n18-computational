import N18.Radial.ChartNeighborsId

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Bank N18.Interpolation.LabelLaw.Ball.Offers

variable (s b : Bool) (i : Fin 13) {x : ℝ}
    (hx : x ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ))

include hx

theorem hat_left : hat (startId s b i) s b x = 1-frac s b i x := by
  have h := lower_key s b i
  have c := hats (startId s b i)
  simp only [hat,if_pos h.1,h.2.1,h.2.2]
  rw [h.2.1,h.2.2] at c
  exact Hats.hat_down c (room s b i) (inside s b i hx)

theorem hat_right : hat (nextId s b i) s b x = frac s b i x := by
  have h := upper_key s b i
  have c := hats (nextId s b i)
  simp only [hat,if_pos h.1,h.2.1,h.2.2]
  rw [h.2.1,h.2.2] at c
  exact Hats.hat_up c (room s b i) (inside s b i hx)

theorem hat_else (j : Fin 22) (hl : j ≠ startId s b i) (hr : j ≠ nextId s b i) :
    hat j s b x = 0 := by
  simp only [hat]
  split
  · next h =>
    have g := away s b i j hl hr h
    apply Hats.hat_zero (hats j)
    rcases of_decide_eq_true g with ⟨a,c⟩|⟨a,c⟩
    · exact .inl ⟨hx.2.trans (Rat.cast_le.mpr a),Rat.cast_lt.mpr c⟩
    · exact .inr ⟨(Rat.cast_le.mpr a).trans hx.1,Rat.cast_lt.mpr c⟩
  · rfl

theorem hat_sum (X : Fin 22 → ℝ) :
    ∑ j, X j * hat j s b x = blend (frac s b i x) (X (startId s b i)) (X (nextId s b i)) := by
  have h : ({startId s b i,nextId s b i} : Finset (Fin 22)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset h (by
    intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    rw [hat_else s b i hx j hj.1 hj.2,mul_zero])]
  rw [Finset.sum_pair (distinct s b i),hat_left s b i hx,hat_right s b i hx,blend]
  ring

end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball
