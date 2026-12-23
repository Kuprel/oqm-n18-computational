import N18.Harmonic.Catalog2

namespace N18.Harmonic

def levels2_4 := (include_str "input/levels2_4.txt")

theorem upper2_4 :
    Packet.checkHigh law2_4 large2 threshold2 levels2_4 = true := by
  native_decide

#print axioms upper2_4
end N18.Harmonic
