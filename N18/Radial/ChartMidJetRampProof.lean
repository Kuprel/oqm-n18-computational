import N18.Radial.ChartMidJetRamp
import N18.Radial.ChartMidJetBlendProof

namespace N18.Radial.Fast.ShortProduct.Ramp

theorem positive {a : Word} (h : Fused.fixed a = true) : Bolt.nearby a = true := by
  simp only [Fused.fixed,Bool.and_eq_true] at h
  exact h.1.1.1

theorem lo_eq {a : Word} (h : Fused.fixed a = true) (x : Word) : lo a x = Blend.lo a x := by
  simp only [Fused.fixed,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [lo,Blend.lo,Lanes.minimum,h.1.1.2,if_true]
  split <;> rfl

theorem hi_eq {a : Word} (h : Fused.fixed a = true) (x : Word) : hi a x = Blend.hi a x := by
  simp only [Fused.fixed,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₀ : ¬(0:UInt64).toInt64 ≤ -a.hi := by
    have q := h.1.2
    rw [Int64.lt_iff_toInt_lt] at q
    rw [Int64.le_iff_toInt_le]
    omega
  simp only [hi,Blend.hi,Lanes.minimum,if_neg h₀,if_pos h.2]
  split <;> rfl

theorem blend_eq (l : Lookup) (x y : Word) :
    blend l x y = (Fused.interpolate l.left x y).hull (Fused.interpolate l.right x y) := by
  rw [← Blend.blend_eq,blend]
  split
  · rename_i h
    simp only [narrow,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨x₀,y₀⟩,p⟩,q⟩,u⟩,v⟩ := h
    have m : Blend.narrow l x y = true := by
      simp only [Blend.narrow,x₀,y₀,positive p,positive q,positive u,positive v,Bool.and_self]
    simp only [Blend.blend,m,if_true,below,above,Blend.below,Blend.above,
      lo_eq p,lo_eq q,lo_eq u,lo_eq v,hi_eq p,hi_eq q,hi_eq u,hi_eq v]
  · rfl

theorem value_eq : value = Fused.value := by
  funext t l z u
  simp only [value,Fused.value,pair,Fused.pair,blend_eq]

theorem sample_eq : sample = Fused.sample := by
  funext t i l q
  simp only [sample,Fused.sample,read,Fused.read,measure,Fused.measure,blend_eq]

end N18.Radial.Fast.ShortProduct.Ramp
