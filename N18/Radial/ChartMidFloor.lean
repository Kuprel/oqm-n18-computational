import N18.Radial.ChartMidHead
import N18.Radial.ChartMidPivot
import N18.Radial.ChartFastBoardProof

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


open N18.Radial.Fast

variable {n m : ℕ}

@[simp] theorem materialize_eq (A : Block n m) : materialize A = A := by
  funext i j
  simp [materialize]

def realBlock (A : Block n m) : Rect n m := fun i j => A i j

theorem floor_gap (a b : ℤ) (hb : 0 < b) :
    (a:ℝ) / b - ((a / b : ℤ):ℝ) ∈ Icc (0:ℝ) 1 := by
  have lo : ((a / b : ℤ):ℝ)*b ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'
  have hi : (a:ℝ) < (((a/b:ℤ):ℝ)+1)*b := by
    have h : a < (a/b+1)*b := by
      linarith only [Int.emod_lt_of_pos a hb,Int.ediv_mul_add_emod a b]
    exact_mod_cast h
  have h : 0 < (b:ℝ) := by exact_mod_cast hb
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ h).mpr lo),
    sub_le_iff_le_add.mpr ((div_le_iff₀ h).mpr (by linarith only [hi]))⟩

namespace Pivot

def correction (u : Words n) (d : ℤ) : Rect n n := fun i j =>
  (u i:ℝ) * u j / d - ((u i * u j / d:ℤ):ℝ)

theorem correction_le (u : Words n) (d : ℤ) (hd : 0 < d) (x : V n) :
    cross (correction u d) x x ≤ (n:ℝ) * normSq x := by
  refine gershgorin (fun i j => ?_) (fun i => ?_) x
  · rw [correction,correction,mul_comm (u i:ℝ),mul_comm (u i)]
  · have e (j : Fin n) : |correction u d i j| ≤ 1 := by
      have h := floor_gap (u i*u j) d hd
      rw [correction,← Int.cast_mul,abs_of_nonneg h.1]
      exact h.2
    exact (Finset.sum_le_sum fun j _ => e j).trans_eq (by simp)

end Pivot

end Moment
end
end N18.Interpolation.Shells
