import N18.Majority.Travel
import N18.Majority.Catalog7
namespace N18.Majority

def budget7 : Budget := ⟨930,1330,2210,2600,1000⟩
def vertices7 := [law7_0,law7_1,law7_2,law7_3,law7_4,law7_5,law7_6,law7_7,law7_8]

theorem geometric7 : geometry budget7 grid7 vertices7 = true := by
  native_decide

#print axioms geometric7
end N18.Majority
