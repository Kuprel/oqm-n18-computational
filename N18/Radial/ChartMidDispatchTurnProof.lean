import N18.Radial.ChartMidDispatchTurn
import N18.Radial.ChartFirstCutCompute
import N18.Radial.ChartMidDispatchTandemInner

namespace N18.Radial.Fast.Refine.Turn

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem pick (j m : ℕ) (x y : ℤ) :
    (if j = 0 ∧ 0 < m then x else
     if j = m ∧ 0 < m then y else ((m : ℤ)*x + j*(y-x)) / m) =
    Cuts.chord j m x y := by
  unfold Cuts.chord
  split
  · next h =>
    have ne : (m : ℤ) ≠ 0 := by exact_mod_cast h.2.ne'
    rw [h.1,Nat.cast_zero,zero_mul,add_zero,Int.mul_ediv_cancel_left _ ne]
  · split
    · next h =>
      have ne : (m : ℤ) ≠ 0 := by exact_mod_cast h.2.ne'
      rw [h.1,← mul_add,add_sub_cancel,Int.mul_ediv_cancel_left _ ne]
    · rfl

theorem segment_eq (j m : ℕ) (x y : ℤ) : segment j m x y = Cuts.segment j m x y := by
  simp only [segment,pick,Cuts.segment]
  split <;> rfl

theorem combine_eq {r : Fin 13 → ℕ} {k : ℕ} (j m : ℕ) (x y : Panel.PairField r k) :
    combine j m x y = Cuts.combine j m x y := by
  simp only [combine,Cuts.combine,merge,Cuts.merge,floorAt,Cuts.floorAt,segment_eq]

end N18.Radial.Fast.Refine.Turn
