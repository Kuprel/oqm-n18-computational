import N18.Majority.Fence
import N18.Majority.Catalog2

namespace N18.Majority

theorem protected2 :
    (Fence.protects law2_0.law law2_1.law grid2 fees2_0 fees2_1 &&
     Fence.protects law2_1.law law2_2.law grid2 fees2_1 fees2_2 &&
     Fence.protects law2_2.law law2_3.law grid2 fees2_2 fees2_3 &&
     Fence.protects law2_3.law law2_4.law grid2 fees2_3 fees2_4) = true := by
  native_decide

#print axioms protected2
end N18.Majority
