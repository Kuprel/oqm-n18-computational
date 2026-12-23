import N18.Radial.ChartTinyArchNormalize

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

theorem rise {x : ℚ} :
    (x:ℝ)*TinyNative.Delta.scale ≤ ((-(-x*TinyNative.Delta.scale).floor:ℤ):ℝ) := by
  have h : x*TinyNative.Delta.scale ≤ ((-(-x*TinyNative.Delta.scale).floor:ℤ):ℚ) := by
    rw [Int.cast_neg,le_neg]
    rw [← neg_mul]
    exact Int.floor_le _
  exact_mod_cast h

theorem booked {w d v c : ℚ} {x B m : ℝ} {es : List Event} {l h : ℤ}
    (hw : 0 < w) (hd : 0 < d) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hl : (l:ℝ) ≤ TinyNative.Delta.scale*x) (hh : 0 < h → (TinyNative.Delta.scale:ℝ)*x ≤ h)
    (hm : 0 ≤ m)
    (test : ∀ y : ℝ, 0 ≤ y → 2*y*m-B ≤ fee y es)
    (valid : (Rank.record w d c es).valid = true)
    (ok : 0 ≤ Rank.maximum l h (Rank.clip v) (Rank.record w d c es).controls 0) :
    (d:ℝ) * (max 0 (m-c))^2 + 2*x*v*max 0 (m-c) ≤
      (w:ℝ)*B + (toQ (Rank.maximum l h (Rank.clip v) (Rank.record w d c es).controls 0):ℝ)*x^2 := by
  let js := es.mergeSort fun a b => a.p ≤ b.p
  have hs : 0 < Reserve.search (Reserve.relief c) js 0 0 0 0 1 := of_decide_eq_true valid
  have hb : 0 ≤ B := by
    have g := test 0 le_rfl
    have hz := Credit.future_zero hs (x := 0) (by simp)
    rw [flows,((List.mergeSort_perm _ _).map (surge _)).sum_eq] at hz
    simpa only [fee,mul_zero,flows,hz,zero_div,zero_mul,zero_sub,neg_nonpos] using g
  have hd' : 0 ≤ -(-d*TinyNative.Delta.scale).floor := by
    have e := rise (x := d)
    have u := (mul_pos (Rat.cast_pos.mpr hd) scale_pos).le.trans e
    exact_mod_cast u
  have hv := clipped v
  have ha := rounded hw.le
  refine normalize ha.1 hd' hv.1 ha.2 rise hv.2 (Credit.relief_le hc) hb hx ?_
  have hz : (0:ℝ) ≤ TinyNative.Delta.scale*x := mul_nonneg scale_pos.le hx
  refine secure ha.1 hd' hv.1 hz hl hh hs (maximum_ok le_rfl ok le_rfl).2 ?_ ?_ ?_
  · rw [Int.cast_zero]
    exact mul_nonneg hm (sq_nonneg _)
  · simp only [Hedge,safe,Int.cast_zero,zero_sub,max_eq_left (show
      -((Reserve.relief c:ℤ):ℝ) ≤ 0 from neg_nonpos.mpr (by exact_mod_cast Credit.relief_nn c)),mul_zero,add_zero,zero_add]
    have h' : (0:ℝ) ≤ Rank.maximum l h (Rank.clip v) (Rank.record w d c es).controls 0 :=
      by exact_mod_cast ok
    positivity
  intro y hy
  rw [Int.cast_zero] at hy
  have hg := test (y/TinyNative.Delta.scale) (div_nonneg hy scale_pos.le)
  rw [fee,mul_div_cancel₀ _ scale_pos.ne'] at hg
  have e := (le_div_iff₀ (pow_pos scale_pos 3)).mp hg
  simp only [Int.cast_zero,mul_zero,sub_zero,zero_mul,zero_add,js,flows,
    ((List.mergeSort_perm _ _).map (surge _)).sum_eq]
  have hsp := scale_pos
  field_simp at e
  unfold flows at e
  linarith only [e]

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
