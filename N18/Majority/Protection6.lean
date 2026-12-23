import N18.Majority.Fence
import N18.Majority.Catalog6
namespace N18.Majority

theorem protected6 : 
    (Fence.protects law6_0.law law6_1.law grid6 fees6_0 fees6_1 &&
     Fence.protects law6_1.law law6_2.law grid6 fees6_1 fees6_2) = true := by
  native_decide

#print axioms protected6
end N18.Majority
