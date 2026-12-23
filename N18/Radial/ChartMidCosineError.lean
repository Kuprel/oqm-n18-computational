import N18.Radial.ChartMidTolerance
import N18.Radial.ChartMidPanel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Rule
open Real

variable {n N : ℕ} {J : Rule n} {f : ℝ → ℝ} {H : ℚ}

theorem cosine_error (hJ : J.Valid) {u : ℝ} (hu : |u| ≤ H) (hH : H ≤ 6) :
    |J.error (fun t => cos (u*t))| ≤ (J.tolerance H:ℝ) := by
  have hc : Continuous (fun t => cos (u*t)) := by fun_prop
  have ht : Continuous (taylor u) := by unfold taylor; fun_prop
  have e : |J.error (fun t => cos (u*t)) - J.error (taylor u)| ≤ 2*(rem:ℝ) := by
    rw [← error_sub hc ht]
    refine abs_error hJ fun t hv => taylor_error ?_
    rw [abs_mul,abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv.2).trans (hu.trans (by exact_mod_cast hH))
  have q := (abs_sub _ _).trans (add_le_add e (abs_neg _ |>.le.trans (J.taylor_bound hu)))
  simp only [sub_neg_eq_add,sub_add_cancel] at q
  simpa only [tolerance,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sum] using q

theorem panel_error (hJ : J.Valid) {m r M : ℝ} (hr : 0 ≤ r) (h : (N:ℝ)*r ≤ H)
    (hH : H ≤ 6) (hf : Spectrum N f) (hb : ∀ x, |f x| ≤ M) :
    |J.error (panel f m r)| ≤ (N+1:ℝ)*(2*M*(J.tolerance H:ℝ)) := by
  have b (i : Fin (N+1)) :
      |J.error (fun t => co i.val (r*t))| ≤ (J.tolerance H:ℝ) := by
    simp only [co,Int.cast_natCast,← mul_assoc]
    refine cosine_error hJ ?_ hH
    rw [abs_of_nonneg (by positivity : 0 ≤ (i.val:ℝ)*r)]
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hr).trans h
  unfold panel
  simpa only [evenPart,sub_eq_add_neg] using
    spectrum_bound (hf.translate m) (fun x => hb _) b

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
