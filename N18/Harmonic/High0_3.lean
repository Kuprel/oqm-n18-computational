import N18.Harmonic.Catalog0

namespace N18.Harmonic

def levels0_3 := (include_str "input/levels0_3.txt")

theorem upper0_3 :
    Packet.checkHigh law0_3 large0 threshold0 levels0_3 = true := by
  native_decide

#print axioms upper0_3
end N18.Harmonic
