import N18.Majority.Fence
import N18.Majority.Catalog3

namespace N18.Majority

theorem protected3 :
    (Fence.protects law3_0.law law3_1.law grid3 fees3_0 fees3_1 &&
     Fence.protects law3_1.law law3_2.law grid3 fees3_1 fees3_2 &&
     Fence.protects law3_2.law law3_3.law grid3 fees3_2 fees3_3 &&
     Fence.protects law3_3.law law3_4.law grid3 fees3_3 fees3_4 &&
     Fence.protects law3_4.law law3_5.law grid3 fees3_4 fees3_5) = true := by
  native_decide

#print axioms protected3
end N18.Majority
