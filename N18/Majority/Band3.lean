import N18.Majority.Coverage
import N18.Majority.Weights3
import N18.Majority.Longitudes3
import N18.Majority.Protection3
import N18.Majority.Part3_0_0
import N18.Majority.Part3_0_1
import N18.Majority.Part3_0_2
import N18.Majority.Part3_0_3
import N18.Majority.Part3_0_4
import N18.Majority.Part3_0_5
import N18.Majority.Part3_0_6
import N18.Majority.Part3_0_7
import N18.Majority.Part3_1_0
import N18.Majority.Part3_1_1
import N18.Majority.Part3_1_2
import N18.Majority.Part3_1_3
import N18.Majority.Part3_1_4
import N18.Majority.Part3_1_5
import N18.Majority.Part3_1_6
import N18.Majority.Part3_1_7
import N18.Majority.Part3_2_0
import N18.Majority.Part3_2_1
import N18.Majority.Part3_2_2
import N18.Majority.Part3_2_3
import N18.Majority.Part3_2_4
import N18.Majority.Part3_2_5
import N18.Majority.Part3_2_6
import N18.Majority.Part3_2_7
import N18.Majority.Part3_3_0
import N18.Majority.Part3_3_1
import N18.Majority.Part3_3_2
import N18.Majority.Part3_3_3
import N18.Majority.Part3_3_4
import N18.Majority.Part3_3_5
import N18.Majority.Part3_3_6
import N18.Majority.Part3_3_7
import N18.Majority.Part3_4_0
import N18.Majority.Part3_4_1
import N18.Majority.Part3_4_2
import N18.Majority.Part3_4_3
import N18.Majority.Part3_4_4
import N18.Majority.Part3_4_5
import N18.Majority.Part3_4_6
import N18.Majority.Part3_4_7
import N18.Majority.Part3_5_0
import N18.Majority.Part3_5_1
import N18.Majority.Part3_5_2
import N18.Majority.Part3_5_3
import N18.Majority.Part3_5_4
import N18.Majority.Part3_5_5
import N18.Majority.Part3_5_6
import N18.Majority.Part3_5_7

namespace N18.Majority

theorem header3 : grid3.tilts.length ≤ 580 ∧
    law3_0.law.bias = 120000 ∧ law3_5.law.bias = 140000 := by
  native_decide

theorem rows3_0 : EveryTilt law3_0 grid3 fees3_0 := by
  have a := checked_portion passed3_0_0
  have a := a.join (checked_portion passed3_0_1)
  have a := a.join (checked_portion passed3_0_2)
  have a := a.join (checked_portion passed3_0_3)
  have a := a.join (checked_portion passed3_0_4)
  have a := a.join (checked_portion passed3_0_5)
  have a := a.join (checked_portion passed3_0_6)
  have a := a.join (checked_portion passed3_0_7)
  exact a.done header3.1

theorem rows3_1 : EveryTilt law3_1 grid3 fees3_1 := by
  have a := checked_portion passed3_1_0
  have a := a.join (checked_portion passed3_1_1)
  have a := a.join (checked_portion passed3_1_2)
  have a := a.join (checked_portion passed3_1_3)
  have a := a.join (checked_portion passed3_1_4)
  have a := a.join (checked_portion passed3_1_5)
  have a := a.join (checked_portion passed3_1_6)
  have a := a.join (checked_portion passed3_1_7)
  exact a.done header3.1

theorem rows3_2 : EveryTilt law3_2 grid3 fees3_2 := by
  have a := checked_portion passed3_2_0
  have a := a.join (checked_portion passed3_2_1)
  have a := a.join (checked_portion passed3_2_2)
  have a := a.join (checked_portion passed3_2_3)
  have a := a.join (checked_portion passed3_2_4)
  have a := a.join (checked_portion passed3_2_5)
  have a := a.join (checked_portion passed3_2_6)
  have a := a.join (checked_portion passed3_2_7)
  exact a.done header3.1

theorem rows3_3 : EveryTilt law3_3 grid3 fees3_3 := by
  have a := checked_portion passed3_3_0
  have a := a.join (checked_portion passed3_3_1)
  have a := a.join (checked_portion passed3_3_2)
  have a := a.join (checked_portion passed3_3_3)
  have a := a.join (checked_portion passed3_3_4)
  have a := a.join (checked_portion passed3_3_5)
  have a := a.join (checked_portion passed3_3_6)
  have a := a.join (checked_portion passed3_3_7)
  exact a.done header3.1

theorem rows3_4 : EveryTilt law3_4 grid3 fees3_4 := by
  have a := checked_portion passed3_4_0
  have a := a.join (checked_portion passed3_4_1)
  have a := a.join (checked_portion passed3_4_2)
  have a := a.join (checked_portion passed3_4_3)
  have a := a.join (checked_portion passed3_4_4)
  have a := a.join (checked_portion passed3_4_5)
  have a := a.join (checked_portion passed3_4_6)
  have a := a.join (checked_portion passed3_4_7)
  exact a.done header3.1

theorem rows3_5 : EveryTilt law3_5 grid3 fees3_5 := by
  have a := checked_portion passed3_5_0
  have a := a.join (checked_portion passed3_5_1)
  have a := a.join (checked_portion passed3_5_2)
  have a := a.join (checked_portion passed3_5_3)
  have a := a.join (checked_portion passed3_5_4)
  have a := a.join (checked_portion passed3_5_5)
  have a := a.join (checked_portion passed3_5_6)
  have a := a.join (checked_portion passed3_5_7)
  exact a.done header3.1

theorem band3 : Spans 120000 140000 := by
  have a := Ready.of_checks geometric3 longitudes3 weights3
  unfold vertices3 prices3 at a
  have e := protected3
  simp only [Bool.and_eq_true] at e
  have p0 : Spans law3_0.law.bias law3_1.law.bias :=
    a.first rows3_0 rows3_1 e.1.1.1.1
  have a := a.tail
  have p1 : Spans law3_1.law.bias law3_2.law.bias :=
    a.first rows3_1 rows3_2 e.1.1.1.2
  have a := a.tail
  have p2 : Spans law3_2.law.bias law3_3.law.bias :=
    a.first rows3_2 rows3_3 e.1.1.2
  have a := a.tail
  have p3 : Spans law3_3.law.bias law3_4.law.bias :=
    a.first rows3_3 rows3_4 e.1.2
  have a := a.tail
  have p4 : Spans law3_4.law.bias law3_5.law.bias :=
    a.first rows3_4 rows3_5 e.2
  rw [← header3.2.1, ← header3.2.2]
  exact (((p0.join p1).join p2).join p3).join p4

#print axioms band3
end N18.Majority
