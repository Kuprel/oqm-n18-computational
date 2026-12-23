import N18.Radial.ChartMidSchur

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n : ℕ}

namespace Pivot

theorem upper_ok {A : Block (n+1) (n+1)} {M t : ℤ} (h : upper A M t = true)
    (x : V n) (hx : normSq x ≤ 1) :
    cross (realBlock A) (head 1 x) (head 1 x) ≤ (M:ℝ) := by
  rw [upper,Bool.and_eq_true,decide_eq_true_eq,materialize_eq] at h
  let diag : V (n+1) := fun i => if i = 0 then (M:ℝ)-t else (t:ℝ)
  have e : realBlock (shift A M t) =
      fun i j => (if i = j then diag i else 0) - realBlock A i j := by
    funext i j
    simp only [shift,realBlock,diag,Int.cast_sub]
    split_ifs <;> simp
  have v := sound _ h.2 (head 1 x)
  rw [e,cross_sub,cross_diagonal,Fin.sum_univ_succ] at v
  simp only [head,diag,Fin.cons_zero,Fin.cons_succ,Fin.succ_ne_zero,if_true,
    if_false,one_pow,mul_one,← Finset.mul_sum] at v
  have hp := mul_le_of_le_one_right (show (0:ℝ) ≤ t by exact_mod_cast h.1) hx
  change 0 ≤ (M:ℝ) - t + (t:ℝ) * normSq x -
    cross (realBlock A) (head 1 x) (head 1 x) at v
  linarith only [v,hp]

end Pivot

end Moment
end
end N18.Interpolation.Shells
