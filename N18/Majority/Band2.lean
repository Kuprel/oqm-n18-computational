import N18.Majority.Coverage
import N18.Majority.Weights2
import N18.Majority.Longitudes2
import N18.Majority.Protection2
import N18.Majority.Part2_0_0
import N18.Majority.Part2_0_1
import N18.Majority.Part2_0_2
import N18.Majority.Part2_0_3
import N18.Majority.Part2_0_4
import N18.Majority.Part2_0_5
import N18.Majority.Part2_0_6
import N18.Majority.Part2_0_7
import N18.Majority.Part2_1_0
import N18.Majority.Part2_1_1
import N18.Majority.Part2_1_2
import N18.Majority.Part2_1_3
import N18.Majority.Part2_1_4
import N18.Majority.Part2_1_5
import N18.Majority.Part2_1_6
import N18.Majority.Part2_1_7
import N18.Majority.Part2_2_0
import N18.Majority.Part2_2_1
import N18.Majority.Part2_2_2
import N18.Majority.Part2_2_3
import N18.Majority.Part2_2_4
import N18.Majority.Part2_2_5
import N18.Majority.Part2_2_6
import N18.Majority.Part2_2_7
import N18.Majority.Part2_3_0
import N18.Majority.Part2_3_1
import N18.Majority.Part2_3_2
import N18.Majority.Part2_3_3
import N18.Majority.Part2_3_4
import N18.Majority.Part2_3_5
import N18.Majority.Part2_3_6
import N18.Majority.Part2_3_7
import N18.Majority.Part2_4_0
import N18.Majority.Part2_4_1
import N18.Majority.Part2_4_2
import N18.Majority.Part2_4_3
import N18.Majority.Part2_4_4
import N18.Majority.Part2_4_5
import N18.Majority.Part2_4_6
import N18.Majority.Part2_4_7

namespace N18.Majority

theorem header2 : grid2.tilts.length ≤ 650 ∧
    law2_0.law.bias = 110000 ∧ law2_4.law.bias = 120000 := by
  native_decide

theorem rows2_0 : EveryTilt law2_0 grid2 fees2_0 := by
  have a := checked_portion passed2_0_0
  have a := a.join (checked_portion passed2_0_1)
  have a := a.join (checked_portion passed2_0_2)
  have a := a.join (checked_portion passed2_0_3)
  have a := a.join (checked_portion passed2_0_4)
  have a := a.join (checked_portion passed2_0_5)
  have a := a.join (checked_portion passed2_0_6)
  have a := a.join (checked_portion passed2_0_7)
  exact a.done header2.1

theorem rows2_1 : EveryTilt law2_1 grid2 fees2_1 := by
  have a := checked_portion passed2_1_0
  have a := a.join (checked_portion passed2_1_1)
  have a := a.join (checked_portion passed2_1_2)
  have a := a.join (checked_portion passed2_1_3)
  have a := a.join (checked_portion passed2_1_4)
  have a := a.join (checked_portion passed2_1_5)
  have a := a.join (checked_portion passed2_1_6)
  have a := a.join (checked_portion passed2_1_7)
  exact a.done header2.1

theorem rows2_2 : EveryTilt law2_2 grid2 fees2_2 := by
  have a := checked_portion passed2_2_0
  have a := a.join (checked_portion passed2_2_1)
  have a := a.join (checked_portion passed2_2_2)
  have a := a.join (checked_portion passed2_2_3)
  have a := a.join (checked_portion passed2_2_4)
  have a := a.join (checked_portion passed2_2_5)
  have a := a.join (checked_portion passed2_2_6)
  have a := a.join (checked_portion passed2_2_7)
  exact a.done header2.1

theorem rows2_3 : EveryTilt law2_3 grid2 fees2_3 := by
  have a := checked_portion passed2_3_0
  have a := a.join (checked_portion passed2_3_1)
  have a := a.join (checked_portion passed2_3_2)
  have a := a.join (checked_portion passed2_3_3)
  have a := a.join (checked_portion passed2_3_4)
  have a := a.join (checked_portion passed2_3_5)
  have a := a.join (checked_portion passed2_3_6)
  have a := a.join (checked_portion passed2_3_7)
  exact a.done header2.1

theorem rows2_4 : EveryTilt law2_4 grid2 fees2_4 := by
  have a := checked_portion passed2_4_0
  have a := a.join (checked_portion passed2_4_1)
  have a := a.join (checked_portion passed2_4_2)
  have a := a.join (checked_portion passed2_4_3)
  have a := a.join (checked_portion passed2_4_4)
  have a := a.join (checked_portion passed2_4_5)
  have a := a.join (checked_portion passed2_4_6)
  have a := a.join (checked_portion passed2_4_7)
  exact a.done header2.1

theorem band2 : Spans 110000 120000 := by
  have a := Ready.of_checks geometric2 longitudes2 weights2
  unfold vertices2 prices2 at a
  have e := protected2
  simp only [Bool.and_eq_true] at e
  have p0 : Spans law2_0.law.bias law2_1.law.bias :=
    a.first rows2_0 rows2_1 e.1.1.1
  have a := a.tail
  have p1 : Spans law2_1.law.bias law2_2.law.bias :=
    a.first rows2_1 rows2_2 e.1.1.2
  have a := a.tail
  have p2 : Spans law2_2.law.bias law2_3.law.bias :=
    a.first rows2_2 rows2_3 e.1.2
  have a := a.tail
  have p3 : Spans law2_3.law.bias law2_4.law.bias :=
    a.first rows2_3 rows2_4 e.2
  rw [← header2.2.1, ← header2.2.2]
  exact ((p0.join p1).join p2).join p3

#print axioms band2
end N18.Majority
