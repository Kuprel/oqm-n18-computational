import N18.Majority.Fees7_6

namespace N18.Majority

def steps7_6_2 := (include_str "input/steps7_6_2")

theorem passed7_6_2 :
    Packet.checkTapered (Packet.schedule taper7) law7_6 grid7 fees7_6 steps7_6_2 131 65 = true := by
  native_decide

#print axioms passed7_6_2
end N18.Majority
