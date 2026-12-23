import N18.Harmonic.Catalog4

namespace N18.Harmonic

def levels4_0 := (include_str "input/levels4_0.txt")

theorem upper4_0 :
    Packet.checkHigh law4_0 large4 threshold4 levels4_0 = true := by
  native_decide

#print axioms upper4_0
end N18.Harmonic
