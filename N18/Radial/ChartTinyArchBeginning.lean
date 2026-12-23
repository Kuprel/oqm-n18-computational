import N18.Radial.ChartTinyArchInitial

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

open TinyNative.Delta.Curve

set_option maxHeartbeats 1100000 in
theorem begin_zero {es : List Event} {d r c h v z w t : ℤ} {M B x : ℝ}
    (hw : 0 ≤ w) (ht : 0 ≤ t) (hv : 0 ≤ v) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hh : 0 < h → x ≤ (h:ℝ))
    (hs : 0 < Reserve.search c es 0 d 0 0 r)
    (hf : ∀ g ∈ (headCost w t c es d).1, Protected 0 0 v z g)
    (hs' : ∀ g ∈ (headCost w t c es d).2, Protected 0 h v z g)
    (hm : 0 ≤ M)
    (hr : ∀ y : ℝ, 0 ≤ y → 2*y*M - B ≤ (d:ℝ)*y^2 + flows y es) :
    Hedge w t v z x (max 0 (M-c)) (max 0 (M-c)) B := by
  have ha := scale_pos
  have hw' : 0 ≤ (w:ℝ)*TinyNative.Delta.scale := mul_nonneg (by exact_mod_cast hw) ha.le
  have hv' : 0 ≤ (v:ℝ)*TinyNative.Delta.scale := mul_nonneg (by exact_mod_cast hv) ha.le
  have hz' : 0 ≤ (z:ℝ)*TinyNative.Delta.scale^2 := mul_nonneg (by exact_mod_cast hz) (sq_nonneg _)
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  have hc' : (0:ℝ) ≤ c := by exact_mod_cast hc
  induction es generalizing d r with
  | nil =>
    rw [Reserve.search] at hs
    have hd : d = 0 := by split at hs <;> omega
    simp only [hd,Int.cast_zero,zero_mul,zero_add,flows,List.map_nil,List.sum_nil] at hr
    obtain ⟨e,f⟩ := last_price (p := 0) (b := 0) hm (fun y hy => by simpa using hr y hy)
    rw [e,max_eq_left (sub_nonpos.mpr hc')]
    simp only [Hedge,safe,mul_zero,add_zero]
    exact add_nonneg (mul_nonneg hw' f) (mul_nonneg hz' (sq_nonneg x))
  | cons e es ih =>
    rw [Reserve.search] at hs
    split at hs
    case isFalse => omega
    rename_i he
    have hp : (0:ℝ) ≤ e.p := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at he
      exact_mod_cast he.1.1.1
    simp only [sub_zero,add_zero,zero_add,zero_mul] at hs
    rw [headCost] at hf hs'
    have flow (y : ℝ) : flows y (e::es) = (e.d:ℝ)*(max 0 (y-e.p))^2+flows y es :=
      by simp [flows,surge]
    by_cases h0 : e.p = 0
    · simp only [h0,if_true,mul_zero] at hs hf hs'
      refine ih hs hf hs' ?_
      intro y hy
      have u := hr y hy
      rw [flow,h0,Int.cast_zero,sub_zero,max_eq_right hy] at u
      push_cast
      linarith only [u]
    simp only [if_neg h0,List.forall_mem_singleton] at hf hs'
    have htop (y : ℝ) (hy : 0 ≤ y) := protects hy (by simpa using hy : ((0:ℤ):ℝ) ≤ y)
      (by omega : 0 < (0:ℤ) → y ≤ ((0:ℤ):ℝ)) hf
    push_cast at htop
    rcases le_or_gt ((d:ℝ)*e.p) M with h₁|h₁
    · refine secure hw ht hv hx (by simpa using hx) hh hs hs' (by exact_mod_cast h₁) ?_ ?_
      · simpa only [Hedge,Int.cast_sub,Int.cast_mul] using htop x hx
      intro y hy
      have u := hr y (hp.trans hy)
      rw [flow,max_eq_right (sub_nonneg.mpr hy)] at u
      push_cast
      linarith only [u]
    refine first_price ht' hv' hw' hz' hx hc' hp hm h₁ ?_ htop
    intro y hy hy'
    have u := hr y hy
    rw [flow,max_eq_left (sub_nonpos.mpr hy'),Credit.future_zero hs hy'] at u
    simpa using u

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
