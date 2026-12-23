import N18.Majority.Travel
import N18.Majority.Catalog1
namespace N18.Majority

def budget1 : Budget := ⟨2140,1700,5470,5830,2500⟩
def vertices1 := [law1_0,law1_1,law1_2]

theorem geometric1 : geometry budget1 grid1 vertices1 = true := by
  native_decide

#print axioms geometric1
end N18.Majority
