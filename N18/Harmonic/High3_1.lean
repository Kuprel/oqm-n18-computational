import N18.Harmonic.Catalog3

namespace N18.Harmonic

def levels3_1 := (include_str "input/levels3_1.txt")

theorem upper3_1 :
    Packet.checkHigh law3_1 large3 threshold3 levels3_1 = true := by
  native_decide

#print axioms upper3_1
end N18.Harmonic
