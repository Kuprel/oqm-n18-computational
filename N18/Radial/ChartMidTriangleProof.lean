import N18.Radial.ChartMidTriangle
import N18.Radial.ChartMidFuelProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Fuel
open Finset

theorem lower_ok (A : Affine) (v : Fin 8 → Int) :
    (lower A).square v = A.square v := by
  let R := fun i j => v i * (A.dot i j * v j)
  have split (i j : Fin 8) :
      v i * ((lower A).dot i j * v j) =
        (if j.val ≤ i.val then R i j else 0) +
        (if j.val < i.val then R j i else 0) := by
    simp only [lower,Affine.dot,cache_ok,R]
    split_ifs <;> ring
  have rot : (∑ i : Fin 8, ∑ j : Fin 8, if j.val < i.val then R j i else 0) =
      ∑ i : Fin 8, ∑ j : Fin 8, if i.val < j.val then R i j else 0 := sum_comm
  simp only [Affine.square,sumI_eq,Finset.mul_sum,split,Finset.sum_add_distrib,rot]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j.val ≤ i.val
  · simp only [if_pos e,if_neg (not_lt_of_ge e),add_zero,R]
  · simp only [if_neg e,if_pos (lt_of_not_ge e),zero_add,R]

theorem support_ok (A : Affine) (v : Cache 8 Int) :
    Pool.support (lower A) v = Pool.support A v := by
  rw [Pool.support,lower_ok]
  rfl

variable {r c : Nat}

theorem sweep_ok (A : Affine) (V : Pool.Nets r c (Cache 8 Int)) :
    Pool.sweep (lower A) V = Pool.sweep A V := by
  simp only [Pool.sweep,support_ok]

theorem charge_eq (P : Pool.Group r c) (V : Pool.Nets r c (Cache 8 Int)) (T : Terms)
    (m : Fin r → Fin c → Int) (e : Fin 9 → Fin 89) :
    charge P V T m (cache e) = Pool.invoice P V T m e := by
  rw [← invoice_eq]
  simp only [charge,sweep_ok,invoice]

end Fuel

end N18.Radial.MidCalc
