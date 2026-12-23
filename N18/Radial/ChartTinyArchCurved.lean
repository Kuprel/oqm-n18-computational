import N18.Radial.ChartTinyArchBeginning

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
theorem curved {w d v c : ℚ} {x B m : ℝ} {es : List Event} {l h : ℤ}
    (hw : 0 < w) (hd : 0 < d) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hl : (l:ℝ) ≤ TinyNative.Delta.scale*x) (hh : 0 < h → (TinyNative.Delta.scale:ℝ)*x ≤ h)
    (hm : 0 ≤ m)
    (test : ∀ y : ℝ, 0 ≤ y → 2*y*m-B ≤ fee y es)
    (valid : (Rank.record w d c es).valid = true)
    (ok : 0 ≤ Curve.rate l h (Rank.clip v) (Curve.bundle w d c es)) :
    (d:ℝ) * (max 0 (m-c))^2 + 2*x*v*max 0 (m-c) ≤
      (w:ℝ)*B + (toQ (Curve.rate l h (Rank.clip v) (Curve.bundle w d c es)):ℝ)*x^2 := by
  by_cases e : l ≠ 0
  · simp only [Curve.rate,if_neg e] at ok ⊢
    exact booked hw hd hc hx hl hh hm test valid ok
  have eq := not_not.mp e
  subst l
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
  let a := (w*TinyNative.Delta.scale).floor
  let t := -(-d*TinyNative.Delta.scale).floor
  let j := Curve.headCost a t (Reserve.relief c) js 0
  let f := Rank.maximum 0 0 (Rank.clip v) j.1 0
  let z := Rank.maximum 0 h (Rank.clip v) j.2 f
  change 0 ≤ (if 0 ≤ f then z else -1) at ok
  have hf : 0 ≤ f := by split at ok <;> omega
  rw [if_pos hf] at ok
  rw [Curve.rate,if_pos rfl]
  change Hedge a t (Rank.clip v) (if 0 ≤ f then z else -1) _ _ _ _
  rw [if_pos hf]
  have hu := maximum_ok hf ok le_rfl
  refine begin_zero ha.1 hd' hv.1 ok (Credit.relief_nn c) hz hh hs
    (maximum_ok le_rfl hf hu.1).2 hu.2 (mul_nonneg hm (sq_nonneg _)) ?_
  intro y hy
  have hg := test (y/TinyNative.Delta.scale) (div_nonneg hy scale_pos.le)
  rw [fee,mul_div_cancel₀ _ scale_pos.ne'] at hg
  have e := (le_div_iff₀ (pow_pos scale_pos 3)).mp hg
  simp only [Int.cast_zero,zero_mul,zero_add,js,flows,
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
