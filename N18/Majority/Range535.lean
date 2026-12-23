import N18.Majority.Range539
import N18.Majority.Band7

/-! # Joining the verified bias intervals down to p = 107/200 -/
namespace N18.Majority

theorem range535 : Spans 70000 140000 :=
  band7.join range539

#print axioms range535
end N18.Majority
