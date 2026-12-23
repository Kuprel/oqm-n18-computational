import N18.Majority.Range545
import N18.Majority.Band5

/-! # Joining the verified bias intervals down to p = 27/50 -/
namespace N18.Majority

theorem range54 : Spans 80000 140000 :=
  band5.join range545

#print axioms range54
end N18.Majority
