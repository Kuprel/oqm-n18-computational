import N18.Majority.Travel
import N18.Majority.Catalog3
namespace N18.Majority

def budget3 : Budget := ⟨2710,1960,6480,6900,4000⟩
def vertices3 := [law3_0,law3_1,law3_2,law3_3,law3_4,law3_5]

theorem geometric3 : geometry budget3 grid3 vertices3 = true := by
  native_decide

#print axioms geometric3
end N18.Majority
