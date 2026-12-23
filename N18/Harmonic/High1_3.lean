import N18.Harmonic.Catalog1

namespace N18.Harmonic

def levels1_3 := (include_str "input/levels1_3.txt")

theorem upper1_3 :
    Packet.checkHigh law1_3 large1 threshold1 levels1_3 = true := by
  native_decide

#print axioms upper1_3
end N18.Harmonic
