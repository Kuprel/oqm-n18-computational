import N18.Majority.Coverage
import N18.Majority.Weights0
import N18.Majority.Longitudes0
import N18.Majority.Protection0
import N18.Majority.Part0_0_0
import N18.Majority.Part0_0_1
import N18.Majority.Part0_0_2
import N18.Majority.Part0_0_3
import N18.Majority.Part0_0_4
import N18.Majority.Part0_0_5
import N18.Majority.Part0_0_6
import N18.Majority.Part0_0_7
import N18.Majority.Part0_1_0
import N18.Majority.Part0_1_1
import N18.Majority.Part0_1_2
import N18.Majority.Part0_1_3
import N18.Majority.Part0_1_4
import N18.Majority.Part0_1_5
import N18.Majority.Part0_1_6
import N18.Majority.Part0_1_7
import N18.Majority.Part0_2_0
import N18.Majority.Part0_2_1
import N18.Majority.Part0_2_2
import N18.Majority.Part0_2_3
import N18.Majority.Part0_2_4
import N18.Majority.Part0_2_5
import N18.Majority.Part0_2_6
import N18.Majority.Part0_2_7

namespace N18.Majority

theorem header0 : grid0.tilts.length ≤ 819 ∧
    law0_0.law.bias = 100000 ∧ law0_2.law.bias = 105000 := by
  native_decide

theorem rows0_0 : EveryTilt law0_0 grid0 fees0_0 := by
  have a := checked_portion passed0_0_0
  have a := a.join (checked_portion passed0_0_1)
  have a := a.join (checked_portion passed0_0_2)
  have a := a.join (checked_portion passed0_0_3)
  have a := a.join (checked_portion passed0_0_4)
  have a := a.join (checked_portion passed0_0_5)
  have a := a.join (checked_portion passed0_0_6)
  have a := a.join (checked_portion passed0_0_7)
  exact a.done header0.1

theorem rows0_1 : EveryTilt law0_1 grid0 fees0_1 := by
  have a := checked_portion passed0_1_0
  have a := a.join (checked_portion passed0_1_1)
  have a := a.join (checked_portion passed0_1_2)
  have a := a.join (checked_portion passed0_1_3)
  have a := a.join (checked_portion passed0_1_4)
  have a := a.join (checked_portion passed0_1_5)
  have a := a.join (checked_portion passed0_1_6)
  have a := a.join (checked_portion passed0_1_7)
  exact a.done header0.1

theorem rows0_2 : EveryTilt law0_2 grid0 fees0_2 := by
  have a := checked_portion passed0_2_0
  have a := a.join (checked_portion passed0_2_1)
  have a := a.join (checked_portion passed0_2_2)
  have a := a.join (checked_portion passed0_2_3)
  have a := a.join (checked_portion passed0_2_4)
  have a := a.join (checked_portion passed0_2_5)
  have a := a.join (checked_portion passed0_2_6)
  have a := a.join (checked_portion passed0_2_7)
  exact a.done header0.1

theorem band0 : Spans 100000 105000 := by
  have a := Ready.of_checks geometric0 longitudes0 weights0
  unfold vertices0 prices0 at a
  have e := protected0
  simp only [Bool.and_eq_true] at e
  have p0 : Spans law0_0.law.bias law0_1.law.bias :=
    a.first rows0_0 rows0_1 e.1
  have a := a.tail
  have p1 : Spans law0_1.law.bias law0_2.law.bias :=
    a.first rows0_1 rows0_2 e.2
  rw [← header0.2.1, ← header0.2.2]
  exact p0.join p1

#print axioms band0
end N18.Majority
