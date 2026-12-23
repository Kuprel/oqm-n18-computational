import N18.Majority.Travel
import N18.Majority.Catalog5
namespace N18.Majority

def budget5 : Budget := ⟨1000,940,2790,2980,1250⟩
def vertices5 := [law5_0,law5_1,law5_2,law5_3,law5_4,law5_5,law5_6,law5_7,law5_8]

theorem geometric5 : geometry budget5 grid5 vertices5 = true := by
  native_decide

#print axioms geometric5
end N18.Majority
