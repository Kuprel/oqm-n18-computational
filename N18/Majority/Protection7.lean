import N18.Majority.Fence
import N18.Majority.Fees7_0
import N18.Majority.Fees7_1
import N18.Majority.Fees7_2
import N18.Majority.Fees7_3
import N18.Majority.Fees7_4
import N18.Majority.Fees7_5
import N18.Majority.Fees7_6
import N18.Majority.Fees7_7
import N18.Majority.Fees7_8

namespace N18.Majority

theorem protected7 :
    (Fence.protects law7_0.law law7_1.law grid7 fees7_0 fees7_1 &&
     Fence.protects law7_1.law law7_2.law grid7 fees7_1 fees7_2 &&
     Fence.protects law7_2.law law7_3.law grid7 fees7_2 fees7_3 &&
     Fence.protects law7_3.law law7_4.law grid7 fees7_3 fees7_4 &&
     Fence.protects law7_4.law law7_5.law grid7 fees7_4 fees7_5 &&
     Fence.protects law7_5.law law7_6.law grid7 fees7_5 fees7_6 &&
     Fence.protects law7_6.law law7_7.law grid7 fees7_6 fees7_7 &&
     Fence.protects law7_7.law law7_8.law grid7 fees7_7 fees7_8) = true := by
  native_decide

#print axioms protected7
end N18.Majority
