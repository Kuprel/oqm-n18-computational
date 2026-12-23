import N18.Radial.ChartMidJetScalarProof

namespace N18.Radial.Fast.ShortProduct.Lanes

theorem minimum_eq {a b c d : Int64} (ha : Small a) (hb : Small b) (hc : Small c) (hd : Small d) :
    minimum a b c d = Bolt.minimum a b c d := by
  simp only [minimum,Bolt.minimum,floor_eq ha hc,floor_eq ha hd,floor_eq hb hc,floor_eq hb hd]

theorem mul_eq (x y : Word) : mul x y = Bolt.mul x y := by
  simp only [mul,Bolt.mul]
  split
  · rename_i h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,a,b,_⟩ := near_bounds ((Bolt.nearby_eq x).symm.trans u)
    obtain ⟨_,c,d,_⟩ := near_bounds ((Bolt.nearby_eq y).symm.trans v)
    rw [minimum_eq a b c d,minimum_eq (small_neg b) (small_neg a) c d]
  · rfl

theorem acc_eq (w x y : Word) : acc w x y = Fused.acc w x y := by
  simp only [acc,Fused.acc]
  split
  · rename_i h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,a,b,_⟩ := near_bounds ((Bolt.nearby_eq x).symm.trans u)
    obtain ⟨_,c,d,_⟩ := near_bounds ((Bolt.nearby_eq y).symm.trans v)
    rw [minimum_eq a b c d,minimum_eq (small_neg b) (small_neg a) c d]
  · rfl

theorem interpolate_eq (u : Ends) (x y : Word) :
    interpolate u x y = Fused.interpolate u x y := by
  simp only [interpolate,acc_eq,mul_eq,Fused.interpolate]

end N18.Radial.Fast.ShortProduct.Lanes
