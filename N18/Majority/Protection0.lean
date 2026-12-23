import N18.Majority.Fence
import N18.Majority.Catalog0

namespace N18.Majority

theorem protected0 :
    (Fence.protects law0_0.law law0_1.law grid0 fees0_0 fees0_1 &&
     Fence.protects law0_1.law law0_2.law grid0 fees0_1 fees0_2) = true := by
  native_decide

#print axioms protected0
end N18.Majority
