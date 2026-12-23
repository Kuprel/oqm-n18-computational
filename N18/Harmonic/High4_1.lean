import N18.Harmonic.Catalog4

namespace N18.Harmonic

def levels4_1 := (include_str "input/levels4_1.txt")

theorem upper4_1 :
    Packet.checkHigh law4_1 large4 threshold4 levels4_1 = true := by
  native_decide

#print axioms upper4_1
end N18.Harmonic
