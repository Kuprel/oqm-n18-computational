import N18.Harmonic.Catalog3

namespace N18.Harmonic

def levels3_4 := (include_str "input/levels3_4.txt")

theorem upper3_4 :
    Packet.checkHigh law3_4 large3 threshold3 levels3_4 = true := by
  native_decide

#print axioms upper3_4
end N18.Harmonic
