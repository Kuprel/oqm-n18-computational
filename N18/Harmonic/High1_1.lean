import N18.Harmonic.Catalog1

namespace N18.Harmonic

def levels1_1 := (include_str "input/levels1_1.txt")

theorem upper1_1 :
    Packet.checkHigh law1_1 large1 threshold1 levels1_1 = true := by
  native_decide

#print axioms upper1_1
end N18.Harmonic
