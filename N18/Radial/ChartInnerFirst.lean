import N18.Radial.ChartInnerMainFirst
import N18.Radial.ChartInnerPoleFirst

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Series N18.Interpolation.LabelLaw.Ball.Offers


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def InnerFirst : Prop :=
  First high (3/50) highPairs innerFirst_0 (763/100) (569/100) ∧
  First high (3/50) highPairs innerFirst_1 (763/100) (524/100) ∧
  First high (3/50) highPairs innerFirst_2 (691/100) (460/100) ∧
  First high (3/50) highPairs innerFirst_3 (636/100) (366/100) ∧
  First high (3/50) highPairs innerFirst_4 (604/100) (300/100) ∧
  First high (3/50) highPairs innerFirst_5 (763/100) (569/100) ∧
  First high (3/50) highPairs innerFirst_6 (763/100) (524/100) ∧
  First high (3/50) highPairs innerFirst_7 (691/100) (460/100) ∧
  First high (3/50) highPairs innerFirst_8 (636/100) (366/100) ∧
  First high (3/50) highPairs innerFirst_9 (604/100) (300/100) ∧
  First high (3/50) highPairs innerFirst_10 (691/100) (460/100) ∧
  First high (3/50) highPairs innerFirst_11 (636/100) (366/100) ∧
  First high (3/50) highPairs innerFirst_12 (604/100) (300/100) ∧
  First high (3/50) highPairs innerFirst_13 (107/100) (569/100) ∧
  First high (3/50) highPairs innerFirst_14 (107/100) (524/100) ∧
  First high (3/50) highPairs innerFirst_15 (107/100) (460/100) ∧
  First high (3/50) highPairs innerFirst_16 (107/100) (366/100) ∧
  First high (3/50) highPairs innerFirst_17 (107/100) (300/100)

theorem InnerFirst.margins (h : InnerFirst) :
    Margins innerFirst high (3/50) highPairs (27/2000) (9/200) := by
  apply all_margins
  intro B hB
  change B ∈ [innerFirst_0,innerFirst_1,innerFirst_2,innerFirst_3,innerFirst_4,innerFirst_5,innerFirst_6,innerFirst_7,innerFirst_8,innerFirst_9,innerFirst_10,innerFirst_11,innerFirst_12,innerFirst_13,innerFirst_14,innerFirst_15,innerFirst_16,innerFirst_17] at hB
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
  obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,u15,u16,u17⟩ := h
  rcases hB with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,InnerMain.caps0 (by decide +kernel),u0⟩
  · exact ⟨_,_,InnerMain.caps1 (by decide +kernel),u1⟩
  · exact ⟨_,_,InnerMain.caps2 (by decide +kernel),u2⟩
  · exact ⟨_,_,InnerMain.caps3 (by decide +kernel),u3⟩
  · exact ⟨_,_,InnerMain.caps4 (by decide +kernel),u4⟩
  · exact ⟨_,_,InnerMain.caps0 (by decide +kernel),u5⟩
  · exact ⟨_,_,InnerMain.caps1 (by decide +kernel),u6⟩
  · exact ⟨_,_,InnerMain.caps2 (by decide +kernel),u7⟩
  · exact ⟨_,_,InnerMain.caps3 (by decide +kernel),u8⟩
  · exact ⟨_,_,InnerMain.caps4 (by decide +kernel),u9⟩
  · exact ⟨_,_,InnerMain.caps2 (by decide +kernel),u10⟩
  · exact ⟨_,_,InnerMain.caps3 (by decide +kernel),u11⟩
  · exact ⟨_,_,InnerMain.caps4 (by decide +kernel),u12⟩
  · exact ⟨_,_,InnerPole.caps0 (by decide +kernel),u13⟩
  · exact ⟨_,_,InnerPole.caps1 (by decide +kernel),u14⟩
  · exact ⟨_,_,InnerPole.caps2 (by decide +kernel),u15⟩
  · exact ⟨_,_,InnerPole.caps3 (by decide +kernel),u16⟩
  · exact ⟨_,_,InnerPole.caps4 (by decide +kernel),u17⟩

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
