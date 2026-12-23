import N18.Majority.Fees7_0

namespace N18.Majority

def steps7_0_0 := (include_str "input/steps7_0_0")

theorem passed7_0_0 :
    Packet.checkTapered (Packet.schedule taper7) law7_0 grid7 fees7_0 steps7_0_0 0 65 = true := by
  native_decide

#print axioms passed7_0_0
end N18.Majority
