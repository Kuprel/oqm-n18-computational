import N18.Majority.Range55
import N18.Majority.Band4

/-! # Joining the verified bias intervals down to p = 109/200 -/
namespace N18.Majority

theorem range545 : Spans 90000 140000 :=
  band4.join range55

#print axioms range545
end N18.Majority
