import N18.Majority.Range54
import N18.Majority.Band6

/-! # Joining the verified bias intervals down to p = 539/1000 -/
namespace N18.Majority

theorem range539 : Spans 78000 140000 :=
  band6.join range54

#print axioms range539
end N18.Majority
