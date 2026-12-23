import N18.Radial.ChartFirstBolt
import N18.Radial.ChartFirstMotionProof

namespace N18.Radial.Fast.ShortProduct.Bolt

theorem neg_eq (i : Int64) : neg i = decide (i < 0) := by rfl
theorem unsigned_eq (i : Int64) : unsigned i = absWord i := by
  simp only [unsigned,neg_eq,decide_eq_true_eq,absWord]

theorem light_eq (i : Int64) : light i = Word.light i := by rfl
theorem usable_eq (x : Word) : usable x = x.usable := by rfl
theorem nearby_eq (x : Word) : nearby x = ShortProduct.nearby x := by rfl

theorem floor_eq (x y : Int64) : floor x y = ShortProduct.floor x y := by
  simp only [floor,ShortProduct.floor,unsigned_eq,neg_eq]

theorem minimum_eq (a b c d : Int64) :
    minimum a b c d = ShortProduct.minimum a b c d := by
  simp only [minimum,ShortProduct.minimum,floor_eq,show (0:UInt64).toInt64 = 0 by rfl]

theorem mul_eq (x y : Word) : mul x y = ShortProduct.mul x y := by
  simp only [mul,ShortProduct.mul,minimum_eq,nearby_eq]

end N18.Radial.Fast.ShortProduct.Bolt

namespace N18.Radial.Fast.Word

open ShortProduct

theorem sumB_eq (x y : Word) : x.sumB y = x.add y := by
  rw [sumB,Bolt.usable_eq,Bolt.usable_eq]
  split
  · next e => rw [add,if_pos e]
  · rfl

theorem oppB_eq (x : Word) : x.oppB = x.opp := by
  rw [oppB,Bolt.usable_eq]
  split
  · next e => rw [opp,if_pos e]
  · rfl

theorem subB_eq (x y : Word) : x.subB y = x.sub y := by
  rw [subB,sumB_eq,oppB_eq,sub]

end N18.Radial.Fast.Word
