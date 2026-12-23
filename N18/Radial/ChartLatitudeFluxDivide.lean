import N18.Radial.ChartLatitudeFluxFare

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

variable {K : Bank.Rates}

theorem Fare.narrow {l r a b : ℝ} {v : Axis → ℝ}
    (h : Fare K l r v) (ha : l ≤ a) (hb : b ≤ r) : Fare K a b v :=
  fun D E x y => h D E (ha.trans x) (y.trans hb)

/-- Each arc in a uniform partition pays its own rate. -/
theorem Fare.divide {n : ℕ} {D E : Rotation} {b : ℝ} {v : ℕ → Axis → ℝ}
    (hd : 0 < D.w) (he : 0 < E.w) (d : D.ε = 1) (e : E.ε = 1) (hb : 0 ≤ b)
    (hr : E.h = D.h+((n+1:ℕ):ℝ)*b)
    (hv : ∀ j < n+1, Fare K (D.h+j*b) (D.h+((j+1:ℕ):ℝ)*b) (v j)) :
    Transit K D E (fun i => b * ∑ j ∈ Finset.range (n+1), v j i) := by
  induction n generalizing E with
  | zero =>
    simp only [zero_add,Nat.cast_one,one_mul] at hr
    have hf := hv 0 (by decide)
    simp only [Nat.cast_zero,zero_mul,add_zero,zero_add,Nat.cast_one,one_mul] at hf
    have q := hf D E le_rfl hr.le (by linarith only [hr,hb]) hd he d e
    refine q.widen fun i => le_of_eq ?_
    rw [sum_range_one,hr,add_sub_cancel_left]
  | succ n ih =>
    have h1 : D.h ≤ D.h+((n+1:ℕ):ℝ)*b :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) hb)
    have h2 : E.h = D.h+((n+1:ℕ):ℝ)*b+b := by
      rw [hr,Nat.cast_succ (n+1),add_mul,one_mul,add_assoc]
    have h3 : D.h+((n+1:ℕ):ℝ)*b ≤ E.h := by linarith only [h2,hb]
    have hp := lt_min hd he
    obtain ⟨M,hm,hw,hε⟩ := between_axes (D:=D) (E:=E) hp
      (min_le_left ..) (min_le_right ..) ⟨h1,h3⟩
    have h4 := hp.trans_le hw
    have h5 := hε.trans d
    have p := ih h4 h5 hm (fun j hj => hv j (by omega))
    have q := hv (n+1) (by omega) M E hm.ge hr.le (hm.le.trans h3) h4 he h5 e
    refine (p.join q).widen fun i => le_of_eq ?_
    rw [sum_range_succ _ (n+1),hm,h2,add_sub_cancel_left,mul_add]


end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
