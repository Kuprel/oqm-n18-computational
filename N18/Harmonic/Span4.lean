import N18.Harmonic.Checklist
import N18.Harmonic.Angles4
import N18.Harmonic.Map4
import N18.Harmonic.Equator4

/-! # Bias 165000/1000000 through 170000/1000000 -/
namespace N18.Harmonic

def batch4 (z0 z1 z2 z3 z4 : String) : Batch :=
  ⟨false,small4,large4,curve4,threshold4,
   ⟨law4_0,witness4_0,z0⟩,
   [⟨law4_1,witness4_1,z1⟩,
    ⟨law4_2,witness4_2,z2⟩,
    ⟨law4_3,witness4_3,z3⟩],
   ⟨law4_4,witness4_4,z4⟩⟩

theorem span4 (z0 z1 z2 z3 z4 : String)
    (hi0 : Packet.checkHigh law4_0 large4 threshold4 z0 = true)
    (hi1 : Packet.checkHigh law4_1 large4 threshold4 z1 = true)
    (hi2 : Packet.checkHigh law4_2 large4 threshold4 z2 = true)
    (hi3 : Packet.checkHigh law4_3 large4 threshold4 z3 = true)
    (hi4 : Packet.checkHigh law4_4 large4 threshold4 z4 = true)
    (lo0 : Tiny.checkLow curve4 law4_0 small4 threshold4 witness4_0 = true)
    (lo1 : Tiny.checkLow curve4 law4_1 small4 threshold4 witness4_1 = true)
    (lo2 : Tiny.checkLow curve4 law4_2 small4 threshold4 witness4_2 = true)
    (lo3 : Tiny.checkLow curve4 law4_3 small4 threshold4 witness4_3 = true)
    (lo4 : Tiny.checkLow curve4 law4_4 small4 threshold4 witness4_4 = true) :
    (batch4 z0 z1 z2 z3 z4).check 165000 170000 = true := by
  have hv := verifiedMap4
  have hp := parameters4
  have hb := bounds4
  have ha := verifiedAngles4
  simp only [Bool.and_eq_true] at hv hp hb ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,law0⟩,law1⟩,law2⟩,law3⟩,law4⟩,b1⟩,b2⟩,b3⟩,b4⟩ := hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hδ,c0⟩,_c1⟩,_c2⟩,_c3⟩,c4⟩,e0⟩,e1⟩,e2⟩,e3⟩,e4⟩ := hp
  obtain ⟨⟨⟨g1,g2⟩,g3⟩,g4⟩ := hb
  have ha₀ : angleCheck false small4.lon = true := ha.1
  have ha₁ : angleCheck false large4.lon = true := ha.2
  simp only [batch4,Batch.check,Batch.path,Batch.step,Batch.vertex,
    Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,ha₀⟩,ha₁⟩,hδ⟩,c0⟩,c4⟩,
    ⟨⟨⟨law0,e0⟩,hi0⟩,lo0⟩⟩,
    ⟨⟨⟨b1,g1⟩,⟨⟨⟨law1,e1⟩,hi1⟩,lo1⟩⟩,
      ⟨⟨⟨b2,g2⟩,⟨⟨⟨law2,e2⟩,hi2⟩,lo2⟩⟩,
      ⟨⟨⟨b3,g3⟩,⟨⟨⟨law3,e3⟩,hi3⟩,lo3⟩⟩,
      ⟨⟨b4,g4⟩,⟨⟨⟨law4,e4⟩,hi4⟩,lo4⟩⟩⟩⟩⟩⟩

#print axioms span4
end N18.Harmonic
