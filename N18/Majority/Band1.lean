import N18.Majority.Coverage
import N18.Majority.Weights1
import N18.Majority.Longitudes1
import N18.Majority.Protection1
import N18.Majority.Part1_0_0
import N18.Majority.Part1_0_1
import N18.Majority.Part1_0_2
import N18.Majority.Part1_0_3
import N18.Majority.Part1_0_4
import N18.Majority.Part1_0_5
import N18.Majority.Part1_0_6
import N18.Majority.Part1_0_7
import N18.Majority.Part1_1_0
import N18.Majority.Part1_1_1
import N18.Majority.Part1_1_2
import N18.Majority.Part1_1_3
import N18.Majority.Part1_1_4
import N18.Majority.Part1_1_5
import N18.Majority.Part1_1_6
import N18.Majority.Part1_1_7
import N18.Majority.Part1_2_0
import N18.Majority.Part1_2_1
import N18.Majority.Part1_2_2
import N18.Majority.Part1_2_3
import N18.Majority.Part1_2_4
import N18.Majority.Part1_2_5
import N18.Majority.Part1_2_6
import N18.Majority.Part1_2_7

namespace N18.Majority

theorem header1 : grid1.tilts.length ≤ 735 ∧
    law1_0.law.bias = 105000 ∧ law1_2.law.bias = 110000 := by
  native_decide

theorem rows1_0 : EveryTilt law1_0 grid1 fees1_0 := by
  have a := checked_portion passed1_0_0
  have a := a.join (checked_portion passed1_0_1)
  have a := a.join (checked_portion passed1_0_2)
  have a := a.join (checked_portion passed1_0_3)
  have a := a.join (checked_portion passed1_0_4)
  have a := a.join (checked_portion passed1_0_5)
  have a := a.join (checked_portion passed1_0_6)
  have a := a.join (checked_portion passed1_0_7)
  exact a.done header1.1

theorem rows1_1 : EveryTilt law1_1 grid1 fees1_1 := by
  have a := checked_portion passed1_1_0
  have a := a.join (checked_portion passed1_1_1)
  have a := a.join (checked_portion passed1_1_2)
  have a := a.join (checked_portion passed1_1_3)
  have a := a.join (checked_portion passed1_1_4)
  have a := a.join (checked_portion passed1_1_5)
  have a := a.join (checked_portion passed1_1_6)
  have a := a.join (checked_portion passed1_1_7)
  exact a.done header1.1

theorem rows1_2 : EveryTilt law1_2 grid1 fees1_2 := by
  have a := checked_portion passed1_2_0
  have a := a.join (checked_portion passed1_2_1)
  have a := a.join (checked_portion passed1_2_2)
  have a := a.join (checked_portion passed1_2_3)
  have a := a.join (checked_portion passed1_2_4)
  have a := a.join (checked_portion passed1_2_5)
  have a := a.join (checked_portion passed1_2_6)
  have a := a.join (checked_portion passed1_2_7)
  exact a.done header1.1

theorem band1 : Spans 105000 110000 := by
  have a := Ready.of_checks geometric1 longitudes1 weights1
  unfold vertices1 prices1 at a
  have e := protected1
  simp only [Bool.and_eq_true] at e
  have p0 : Spans law1_0.law.bias law1_1.law.bias :=
    a.first rows1_0 rows1_1 e.1
  have a := a.tail
  have p1 : Spans law1_1.law.bias law1_2.law.bias :=
    a.first rows1_1 rows1_2 e.2
  rw [← header1.2.1, ← header1.2.2]
  exact p0.join p1

#print axioms band1
end N18.Majority
