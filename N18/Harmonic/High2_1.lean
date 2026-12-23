import N18.Harmonic.Catalog2

namespace N18.Harmonic

def levels2_1 := (include_str "input/levels2_1.txt")

theorem upper2_1 :
    Packet.checkHigh law2_1 large2 threshold2 levels2_1 = true := by
  native_decide

#print axioms upper2_1
end N18.Harmonic
