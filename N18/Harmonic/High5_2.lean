import N18.Harmonic.Catalog5

namespace N18.Harmonic

def levels5_2 := (include_str "input/levels5_2.txt")

theorem upper5_2 :
    Packet.checkHigh law5_2 large5 threshold5 levels5_2 = true := by
  native_decide

#print axioms upper5_2
end N18.Harmonic
