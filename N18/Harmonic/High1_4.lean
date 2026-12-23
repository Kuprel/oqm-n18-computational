import N18.Harmonic.Catalog1

namespace N18.Harmonic

def levels1_4 := (include_str "input/levels1_4.txt")

theorem upper1_4 :
    Packet.checkHigh law1_4 large1 threshold1 levels1_4 = true := by
  native_decide

#print axioms upper1_4
end N18.Harmonic
