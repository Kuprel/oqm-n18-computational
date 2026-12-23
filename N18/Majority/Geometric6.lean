import N18.Majority.Travel
import N18.Majority.Catalog6
namespace N18.Majority

def budget6 : Budget := ⟨820,760,2170,2330,1000⟩
def vertices6 := [law6_0,law6_1,law6_2]

theorem geometric6 : geometry budget6 grid6 vertices6 = true := by
  native_decide

#print axioms geometric6
end N18.Majority
