import N18.Harmonic.Catalog1

namespace N18.Harmonic

def levels1_0 := (include_str "input/levels1_0.txt")

theorem upper1_0 :
    Packet.checkHigh law1_0 large1 threshold1 levels1_0 = true := by
  native_decide

#print axioms upper1_0
end N18.Harmonic
