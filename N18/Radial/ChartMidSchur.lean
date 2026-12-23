import N18.Radial.ChartMidFloor

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


open N18.Radial.Fast

namespace Pivot
variable {n : ℕ}

theorem eliminate_le (A : Block (n+1) (n+1)) (hp : 0 < A 0 0) (y : V n) :
    cross (realBlock (eliminate A)) y y ≤
      cross (fun i j => realBlock A i.succ j.succ) y y -
      (inner (fun i => (traceRow A i:ℝ)) y)^2 / ((4*A 0 0:ℤ):ℝ) := by
  let d := 4*A 0 0
  let u := traceRow A
  let v : V n := fun i => (u i:ℝ)
  have e : realBlock (eliminate A) = fun i j =>
      realBlock A i.succ j.succ -
        (v i*v j/(d:ℝ) - correction u d i j) - (if i=j then (n:ℝ) else 0) := by
    funext i j
    simp only [realBlock,eliminate,materialize_eq,cache_ok,Int.cast_sub,
      correction,u,v,d,sub_sub_cancel]
    split <;> simp
  rw [e,cross_sub,cross_sub,cross_sub,cross_rank,cross_diagonal (fun _ => (n:ℝ)),
    ← Finset.mul_sum]
  have h := correction_le u d (by dsimp [d]; omega) y
  change _ - _ - (n:ℝ)*normSq y ≤ _ - (inner v y)^2 / (d:ℝ)
  linarith only [h]

theorem step {A : Block (n+1) (n+1)} (hp : 0 < A 0 0)
    (h : ∀ y, 0 ≤ cross (realBlock (eliminate A)) y y) (x : V (n+1)) :
    0 ≤ cross (realBlock A) x x := by
  let v := inner (fun i => (traceRow A i:ℝ)) (tail x)
  have hv : inner (fun i : Fin n => realBlock A 0 i.succ + realBlock A i.succ 0)
      (tail x) = v := by simp [v,traceRow,realBlock]
  have p : (0:ℝ) < realBlock A 0 0 := Int.cast_pos.mpr hp
  have e : ((4*A 0 0:ℤ):ℝ) = 4*realBlock A 0 0 := by simp [realBlock]
  have t := (h _).trans (eliminate_le A hp (tail x))
  rw [e] at t
  have w := (div_le_iff₀ (show (0:ℝ) < 4*realBlock A 0 0 by positivity)).mp
    (sub_nonneg.mp t)
  rw [cross_head,hv]
  apply nonneg_of_mul_nonneg_left _ p
  unfold v
  linarith only [w,sq_nonneg (2*realBlock A 0 0*x 0 + v)]

theorem sound (n : ℕ) {A : Block n n} (h : positive n A = true) (x : V n) :
    0 ≤ cross (realBlock A) x x := by
  induction n with
  | zero => simp [cross,inner]
  | succ n ih =>
    rw [positive,Bool.and_eq_true,decide_eq_true_eq] at h
    exact step h.1 (ih h.2) x

end Pivot

end Moment
end
end N18.Interpolation.Shells
