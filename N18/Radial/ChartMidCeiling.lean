import N18.Radial.ChartMidPack

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n : ℕ}

theorem scaled_cross {A : Rect n n} {M : Block n n} {d : ℝ}
    (h : ∀ i j, A i j * d = (M i j:ℝ)) (x : V n) :
    cross A x x * d = cross (realBlock M) x x := by
  simp only [cross,act,inner,Finset.mul_sum,Finset.sum_mul,realBlock]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← h i j]
  ring

namespace Quad

def Ceiling (P : Quad (n+1)) (limit : ℝ) :=
  ∃ (M : Block (n+1) (n+1)) (d : ℝ) (b t : ℤ),
    0 < d ∧ (∀ i j, P.packed i j * d = (M i j:ℝ)) ∧
    (b:ℝ) ≤ limit * d ∧ Pivot.upper M b t = true

theorem Ceiling.valid {P : Quad (n+1)} {limit : ℝ} (h : P.Ceiling limit)
    (x : V n) (hx : normSq x ≤ 1) :
    P.value (head 1 x) ≤ limit := by
  obtain ⟨M,d,b,t,hd,e,l,cert⟩ := h
  apply le_of_mul_le_mul_right _ hd
  rw [← P.packed_value,scaled_cross e]
  exact (Pivot.upper_ok cert x hx).trans l

end Quad

end Moment
end
end N18.Interpolation.Shells
