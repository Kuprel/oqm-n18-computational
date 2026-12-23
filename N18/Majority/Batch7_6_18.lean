import N18.Majority.Fees7_6

namespace N18.Majority

def steps7_6_18 := (include_str "input/steps7_6_18")

theorem passed7_6_18 :
    Packet.checkTapered (Packet.schedule taper7) law7_6 grid7 fees7_6 steps7_6_18 1179 65 = true := by
  native_decide

#print axioms passed7_6_18
end N18.Majority
