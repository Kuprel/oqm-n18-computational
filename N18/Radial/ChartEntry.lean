import N18.Radial.ChartDivision

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed
open Bank Phase N18.Interpolation.LabelLaw.Ball.Offers

def trim (n : ℕ) := (Interval.pad n 1).intersect ⟨0,32*unit⟩

theorem close57_ok {n : ℕ} {x : ℚ} (h : close57 n x = true) : (trim n).Holds x := by
  obtain ⟨hx,hx',h₀,h₁⟩ := of_decide_eq_true h
  apply Interval.Holds.inter
  · apply Interval.pad_ok
    push_cast
    constructor
    · exact_mod_cast h₀
    · exact_mod_cast h₁
  · have e : real 0 = 0 := by simp [real]
    simp only [Interval.Holds,mem_Icc,real_unit,e]
    exact ⟨by exact_mod_cast hx,by exact_mod_cast hx'⟩

def linear (i j : Slot) : ℤ :=
  (i.2.val : ℤ) + j.2.val - i.2.val * (j.2.val:ℤ)

def square (i j : Slot) : ℤ :=
  (if i.2.val+2=j.2.val ∨ j.2.val+2=i.2.val then 4 else 0) +
  (if i.2.val*j.2.val=1 then 6 else 0)

theorem linear_real (i j : Slot) : (linear i j:ℝ) = linearSlot i.2 j.2 := by
  simp [linear,linearSlot]

theorem square_real (i j : Slot) : (square i j:ℝ) = squareSlot i.2 j.2 := by
  unfold square squareSlot
  split_ifs <;> norm_num

def matrixEntry (w : Word) (i j : Slot) :=
  ((trim (if i.1=j.1 then w.same else w.diff)).add
      (Interval.times (linear i j) (trim w.linear))).add
      (Interval.times (square i j) (trim w.square))

theorem entry_ok {w : Word} {x : Coeff} (h : w.check x = true) (i j : Slot) :
    (matrixEntry w i j).Holds (x.eval i j) := by
  simp only [Word.check,Bool.and_eq_true] at h
  have e : (trim (if i.1=j.1 then w.same else w.diff)).Holds
      (if i.1=j.1 then (x.same:ℝ) else x.diff) := by
    split
    · exact close57_ok h.1.1.1
    · exact close57_ok h.1.1.2
  have a := (close57_ok h.1.2).times (linear i j)
  have b := (close57_ok h.2).times (square i j)
  rw [linear_real,mul_comm] at a
  rw [square_real,mul_comm] at b
  exact (e.add a).add b

end Chart.Fixed
end
end N18.Interpolation.LabelLaw.Ball
