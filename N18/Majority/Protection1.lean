import N18.Majority.Fence
import N18.Majority.Catalog1

namespace N18.Majority

theorem protected1 :
    (Fence.protects law1_0.law law1_1.law grid1 fees1_0 fees1_1 &&
     Fence.protects law1_1.law law1_2.law grid1 fees1_1 fees1_2) = true := by
  native_decide

#print axioms protected1
end N18.Majority
