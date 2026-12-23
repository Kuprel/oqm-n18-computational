import N18.Majority.Travel
import N18.Majority.Catalog2
namespace N18.Majority

def budget2 : Budget := ⟨2420,1810,6120,6490,2500⟩
def vertices2 := [law2_0,law2_1,law2_2,law2_3,law2_4]

theorem geometric2 : geometry budget2 grid2 vertices2 = true := by
  native_decide

#print axioms geometric2
end N18.Majority
