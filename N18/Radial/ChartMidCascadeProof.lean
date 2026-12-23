import N18.Radial.ChartMidCascade
import N18.Radial.ChartMidTrunkFieldProof

namespace N18.Radial.Fast.ShortProduct.Cascade

theorem nearby (l h : Int64) :
    Bolt.nearby ⟨l,h,none⟩ = Compact.acceptable l h := by
  simp [Bolt.nearby,Compact.acceptable]

theorem next_eq (l h : Int64) (z : Word) :
    next l h z = Bolt.mul ⟨l,h,none⟩ z := by
  rw [← Lanes.mul_eq,Lanes.mul,nearby]
  rfl

theorem triple_eq (x y z : Word) :
    triple x y z = Bolt.mul (Bolt.mul x y) z := by
  rw [← Lanes.mul_eq x y,Lanes.mul,triple]
  split
  · exact next_eq _ _ _
  · rfl

theorem merge_eq (l h : Int64) (x y : Word) :
    merge l h x y = Fused.acc ⟨l,h,none⟩ x y := by
  rw [← Lanes.acc_eq]
  simp only [merge,Lanes.acc,Fused.addPair,Bolt.usable,Option.isNone_none,Bool.true_and]

theorem pair_eq (x y u v : Word) :
    pair x y u v = Fused.acc (Bolt.mul x y) u v := by
  rw [← Lanes.mul_eq,Lanes.mul,pair]
  split
  · exact merge_eq _ _ _ _
  · rfl

theorem chain_eq (x y u v : Word) :
    chain x y u v = Fused.acc (Bolt.mul (Bolt.mul x y) y) u v := by
  rw [← Lanes.mul_eq x y,Lanes.mul,chain]
  split
  · next h =>
    have hy := (Bool.and_eq_true ..).mp h |>.2
    rw [← Lanes.mul_eq,Lanes.mul,nearby,hy,Bool.and_true]
    dsimp only
    split
    · exact merge_eq _ _ _ _
    · rfl
  · rfl

theorem twice_eq (x y : Word) : twice x y = (x.sumB y).sumB y := by
  rw [twice]
  split
  · next h =>
    have hy := (Bool.and_eq_true ..).mp h |>.2
    have a : x.sumB y = ⟨x.lo+y.lo,x.hi+y.hi,none⟩ := by rw [Word.sumB,if_pos h]
    rw [a,Word.sumB,hy,Bool.and_true]
    simp only [Bolt.usable,Option.isNone_none,Bool.true_and]
  · rfl

end N18.Radial.Fast.ShortProduct.Cascade
