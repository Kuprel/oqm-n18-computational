import N18.Harmonic.Catalog0

namespace N18.Harmonic

def levels0_2 := (include_str "input/levels0_2.txt")

theorem upper0_2 :
    Packet.checkHigh law0_2 large0 threshold0 levels0_2 = true := by
  native_decide

#print axioms upper0_2
end N18.Harmonic
