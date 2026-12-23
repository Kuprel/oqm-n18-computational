import N18.Majority.Travel
import N18.Majority.Catalog4
namespace N18.Majority

def budget4 : Budget := ⟨1325,1210,3830,4060,1250⟩
def vertices4 := [law4_0,law4_1,law4_2,law4_3,law4_4,law4_5,law4_6,law4_7,law4_8]

theorem geometric4 : geometry budget4 grid4 vertices4 = true := by
  native_decide

#print axioms geometric4
end N18.Majority
