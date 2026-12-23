import N18.Radial.ChartMidQuick
import N18.Radial.ChartMidTriangleProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Quick

theorem root_ok (n : Nat) : root n = Nat.sqrt n := by
  dsimp only [root]
  split
  · rename_i h
    apply le_antisymm
    · exact le_of_not_gt fun z => (Nat.lt_succ_sqrt n).not_ge
        ((Nat.mul_le_mul z z).trans h.1)
    · exact le_of_not_gt fun z => h.2.not_ge
        ((Nat.mul_le_mul z z).trans (Nat.sqrt_le n))
  · rfl

theorem width_ok (x : Int) : width x = rootUp x := by
  rw [width,root_ok,rootUp]

theorem eight (f : Fin 8 → Int) :
    sumI f = 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rfl

set_option maxHeartbeats 800000 in
theorem point_eq (A : Affine) (v : Cache 8 Int) :
    point (Fuel.lower A) v = Pool.support (Fuel.lower A) v := by
  simp only [point,width_ok,Pool.support,Affine.square,Affine.offset,eight,zero_add]
  simp [Fuel.lower,Affine.dot]

variable {r c : Nat}

theorem sweep_eq (A : Affine) (V : Pool.Nets r c (Cache 8 Int)) :
    sweep A V = Pool.sweep (Fuel.lower A) V := by
  simp only [sweep,point_eq,Pool.sweep]

theorem charge_eq (P : Pool.Group r c) (V : Pool.Nets r c (Cache 8 Int))
    (T : Terms) (m : Fin r → Fin c → Int) (e : Cache 9 (Fin 89)) :
    charge P V T m e = Fuel.charge P V T m e := by
  simp only [charge,sweep_eq,Fuel.charge]

end Quick

end N18.Radial.MidCalc
