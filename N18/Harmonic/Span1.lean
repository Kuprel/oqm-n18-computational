import N18.Harmonic.Checklist
import N18.Harmonic.Angles1
import N18.Harmonic.Map1
import N18.Harmonic.Equator1

/-! # Bias 145000/1000000 through 150000/1000000 -/
namespace N18.Harmonic

def batch1 (z0 z1 z2 z3 z4 : String) : Batch :=
  ⟨true,small1,large1,curve1,threshold1,
   ⟨law1_0,witness1_0,z0⟩,
   [⟨law1_1,witness1_1,z1⟩,
    ⟨law1_2,witness1_2,z2⟩,
    ⟨law1_3,witness1_3,z3⟩],
   ⟨law1_4,witness1_4,z4⟩⟩

theorem span1 (z0 z1 z2 z3 z4 : String)
    (hi0 : Packet.checkHigh law1_0 large1 threshold1 z0 = true)
    (hi1 : Packet.checkHigh law1_1 large1 threshold1 z1 = true)
    (hi2 : Packet.checkHigh law1_2 large1 threshold1 z2 = true)
    (hi3 : Packet.checkHigh law1_3 large1 threshold1 z3 = true)
    (hi4 : Packet.checkHigh law1_4 large1 threshold1 z4 = true)
    (lo0 : Tiny.checkLow curve1 law1_0 small1 threshold1 witness1_0 = true)
    (lo1 : Tiny.checkLow curve1 law1_1 small1 threshold1 witness1_1 = true)
    (lo2 : Tiny.checkLow curve1 law1_2 small1 threshold1 witness1_2 = true)
    (lo3 : Tiny.checkLow curve1 law1_3 small1 threshold1 witness1_3 = true)
    (lo4 : Tiny.checkLow curve1 law1_4 small1 threshold1 witness1_4 = true) :
    (batch1 z0 z1 z2 z3 z4).check 145000 150000 = true := by
  have hv := verifiedMap1
  have hp := parameters1
  have hb := bounds1
  have ha := verifiedAngles1
  simp only [Bool.and_eq_true] at hv hp hb ha
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,law0⟩,law1⟩,law2⟩,law3⟩,law4⟩,b1⟩,b2⟩,b3⟩,b4⟩ := hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hδ,c0⟩,_c1⟩,_c2⟩,_c3⟩,c4⟩,e0⟩,e1⟩,e2⟩,e3⟩,e4⟩ := hp
  obtain ⟨⟨⟨g1,g2⟩,g3⟩,g4⟩ := hb
  have ha₀ : angleCheck true small1.lon = true := ha.1
  have ha₁ : angleCheck true large1.lon = true := ha.2
  simp only [batch1,Batch.check,Batch.path,Batch.step,Batch.vertex,
    Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hc⟩,ha₀⟩,ha₁⟩,hδ⟩,c0⟩,c4⟩,
    ⟨⟨⟨law0,e0⟩,hi0⟩,lo0⟩⟩,
    ⟨⟨⟨b1,g1⟩,⟨⟨⟨law1,e1⟩,hi1⟩,lo1⟩⟩,
      ⟨⟨⟨b2,g2⟩,⟨⟨⟨law2,e2⟩,hi2⟩,lo2⟩⟩,
      ⟨⟨⟨b3,g3⟩,⟨⟨⟨law3,e3⟩,hi3⟩,lo3⟩⟩,
      ⟨⟨b4,g4⟩,⟨⟨⟨law4,e4⟩,hi4⟩,lo4⟩⟩⟩⟩⟩⟩

#print axioms span1
end N18.Harmonic
