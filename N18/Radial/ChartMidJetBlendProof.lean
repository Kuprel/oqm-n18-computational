import N18.Radial.ChartMidJetBlend
import N18.Radial.ChartMidJetSignsProof

namespace N18.Radial.Fast.ShortProduct.Blend

theorem floor_safe {x y : Int64} (hx : Small x) (hy : Small y) :
    Bolt.light (Lanes.floor x y) = true := by
  rw [Bolt.light_eq,light_iff,Lanes.floor_eq hx hy,Bolt.floor_eq,(ShortProduct.floor_ok hx hy).1]
  have h : |x.toInt * y.toInt| ≤ 79228162514264337593543950336 := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (by decide)
  rw [abs_le] at h
  omega

theorem minimum_safe {a b c d : Int64} (ha : Small a) (hb : Small b) (hc : Small c) (hd : Small d) :
    Bolt.light (Lanes.minimum a b c d) = true := by
  have h₁ := floor_safe ha hc
  have h₂ := floor_safe ha hd
  have h₃ := floor_safe hb hc
  have h₄ := floor_safe hb hd
  have h₅ : Bolt.light (min (Lanes.floor a d) (Lanes.floor b c)) = true := by
    change Bolt.light (if Lanes.floor a d ≤ Lanes.floor b c then Lanes.floor a d else Lanes.floor b c) = true
    split
    · exact h₂
    · exact h₃
  simp only [Lanes.minimum]
  split
  · split
    · exact h₁
    · exact h₃
  · split
    · split
      · exact h₄
      · exact h₂
    · split
      · exact h₂
      · split
        · exact h₃
        · exact h₅

theorem safe {x y : Word} (hx : Bolt.nearby x = true) (hy : Bolt.nearby y = true) :
    Bolt.light (lo x y) = true ∧ Bolt.light (hi x y) = true := by
  obtain ⟨_,a,b,_⟩ := near_bounds ((Bolt.nearby_eq x).symm.trans hx)
  obtain ⟨_,c,d,_⟩ := near_bounds ((Bolt.nearby_eq y).symm.trans hy)
  refine ⟨minimum_safe a b c d,?_⟩
  rw [hi,Bolt.light_eq]
  apply (light_neg _).2
  rw [← Bolt.light_eq]
  exact minimum_safe (small_neg b) (small_neg a) c d

theorem interpolation {e : Ends} {x y : Word}
    (hx : Bolt.nearby x = true) (hy : Bolt.nearby y = true)
    (hp : Bolt.nearby e.p = true) (hq : Bolt.nearby e.q = true) :
    Fused.interpolate e x y = Word.mk (below e x y) (above e x y) none := by
  obtain ⟨a,b⟩ := safe hp hx
  obtain ⟨c,d⟩ := safe hq hy
  rw [← Lanes.interpolate_eq,Lanes.interpolate,Lanes.mul,Lanes.acc,
    if_pos (Bool.and_eq_true_iff.mpr ⟨hp,hx⟩),if_pos (Bool.and_eq_true_iff.mpr ⟨hq,hy⟩)]
  change Fused.addPair ⟨lo e.p x,hi e.p x,none⟩ (lo e.q y) (hi e.q y) = _
  rw [Fused.addPair,if_pos]
  · rfl
  · simp only [Bolt.usable,a,b,c,d]; rfl

theorem blend_eq (l : Lookup) (x y : Word) :
    blend l x y = (Fused.interpolate l.left x y).hull (Fused.interpolate l.right x y) := by
  rw [blend]
  split
  · rename_i h
    simp only [narrow,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨x₀,y₀⟩,p⟩,q⟩,u⟩,v⟩ := h
    rw [interpolation x₀ y₀ p q,interpolation x₀ y₀ u v]
    rfl
  · rfl

theorem value_eq : value = Fused.value := by
  funext t l z u
  simp only [value,Fused.value,pair,Fused.pair,blend_eq]

theorem sample_eq : sample = Fused.sample := by
  funext t i l q
  simp only [sample,Fused.sample,read,Fused.read,measure,Fused.measure,blend_eq]

end N18.Radial.Fast.ShortProduct.Blend
