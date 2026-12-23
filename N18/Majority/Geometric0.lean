import N18.Majority.Travel
import N18.Majority.Catalog0
namespace N18.Majority

def budget0 : Budget := ⟨1920,1700,4950,5320,2500⟩
def vertices0 := [law0_0,law0_1,law0_2]

theorem geometric0 : geometry budget0 grid0 vertices0 = true := by
  native_decide

#print axioms geometric0
end N18.Majority
