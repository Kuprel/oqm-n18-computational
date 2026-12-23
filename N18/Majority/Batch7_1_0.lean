import N18.Majority.Fees7_1

namespace N18.Majority

def steps7_1_0 := (include_str "input/steps7_1_0")

theorem passed7_1_0 :
    Packet.checkTapered (Packet.schedule taper7) law7_1 grid7 fees7_1 steps7_1_0 0 65 = true := by
  native_decide

#print axioms passed7_1_0
end N18.Majority
