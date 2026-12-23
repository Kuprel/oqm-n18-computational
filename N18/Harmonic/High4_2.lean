import N18.Harmonic.Catalog4

namespace N18.Harmonic

def levels4_2 := (include_str "input/levels4_2.txt")

theorem upper4_2 :
    Packet.checkHigh law4_2 large4 threshold4 levels4_2 = true := by
  native_decide

#print axioms upper4_2
end N18.Harmonic
