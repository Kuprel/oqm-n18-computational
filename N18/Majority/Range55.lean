import N18.Majority.Band0
import N18.Majority.Band1
import N18.Majority.Band2
import N18.Majority.Band3

/-! # Verified majority data for 0.55 ≤ p ≤ 0.57 -/
namespace N18.Majority

theorem range55 : Spans 100000 140000 :=
  ((band0.join band1).join band2).join band3

#print axioms range55
end N18.Majority
