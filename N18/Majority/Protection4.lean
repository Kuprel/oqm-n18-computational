import N18.Majority.Fence
import N18.Majority.Catalog4
namespace N18.Majority

theorem protected4 : 
    (Fence.protects law4_0.law law4_1.law grid4 fees4_0 fees4_1 &&
     Fence.protects law4_1.law law4_2.law grid4 fees4_1 fees4_2 &&
     Fence.protects law4_2.law law4_3.law grid4 fees4_2 fees4_3 &&
     Fence.protects law4_3.law law4_4.law grid4 fees4_3 fees4_4 &&
     Fence.protects law4_4.law law4_5.law grid4 fees4_4 fees4_5 &&
     Fence.protects law4_5.law law4_6.law grid4 fees4_5 fees4_6 &&
     Fence.protects law4_6.law law4_7.law grid4 fees4_6 fees4_7 &&
     Fence.protects law4_7.law law4_8.law grid4 fees4_7 fees4_8) = true := by
  native_decide

#print axioms protected4
end N18.Majority
