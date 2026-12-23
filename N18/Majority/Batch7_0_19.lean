import N18.Majority.Fees7_0

namespace N18.Majority

def steps7_0_19 := (include_str "input/steps7_0_19")

theorem passed7_0_19 :
    Packet.checkTapered (Packet.schedule taper7) law7_0 grid7 fees7_0 steps7_0_19 1244 66 = true := by
  native_decide

#print axioms passed7_0_19
end N18.Majority
