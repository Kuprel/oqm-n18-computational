import N18.Harmonic.Catalog1

namespace N18.Harmonic

def levels1_2 := (include_str "input/levels1_2.txt")

theorem upper1_2 :
    Packet.checkHigh law1_2 large1 threshold1 levels1_2 = true := by
  native_decide

#print axioms upper1_2
end N18.Harmonic
