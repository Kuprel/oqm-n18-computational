import N18.Harmonic.Catalog0

namespace N18.Harmonic

def levels0_1 := (include_str "input/levels0_1.txt")

theorem upper0_1 :
    Packet.checkHigh law0_1 large0 threshold0 levels0_1 = true := by
  native_decide

#print axioms upper0_1
end N18.Harmonic
