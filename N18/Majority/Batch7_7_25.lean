import N18.Majority.Fees7_7

namespace N18.Majority

def steps7_7_25 := (include_str "input/steps7_7_25")

theorem passed7_7_25 :
    Packet.checkTapered (Packet.schedule taper7) law7_7 grid7 fees7_7 steps7_7_25 1637 66 = true := by
  native_decide

#print axioms passed7_7_25
end N18.Majority
