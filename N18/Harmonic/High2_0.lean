import N18.Harmonic.Catalog2

namespace N18.Harmonic

def levels2_0 := (include_str "input/levels2_0.txt")

theorem upper2_0 :
    Packet.checkHigh law2_0 large2 threshold2 levels2_0 = true := by
  native_decide

#print axioms upper2_0
end N18.Harmonic
