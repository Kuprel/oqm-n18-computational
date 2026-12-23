import N18.Majority.Fence
import N18.Majority.Catalog5
namespace N18.Majority

theorem protected5 : 
    (Fence.protects law5_0.law law5_1.law grid5 fees5_0 fees5_1 &&
     Fence.protects law5_1.law law5_2.law grid5 fees5_1 fees5_2 &&
     Fence.protects law5_2.law law5_3.law grid5 fees5_2 fees5_3 &&
     Fence.protects law5_3.law law5_4.law grid5 fees5_3 fees5_4 &&
     Fence.protects law5_4.law law5_5.law grid5 fees5_4 fees5_5 &&
     Fence.protects law5_5.law law5_6.law grid5 fees5_5 fees5_6 &&
     Fence.protects law5_6.law law5_7.law grid5 fees5_6 fees5_7 &&
     Fence.protects law5_7.law law5_8.law grid5 fees5_7 fees5_8) = true := by
  native_decide

#print axioms protected5
end N18.Majority
