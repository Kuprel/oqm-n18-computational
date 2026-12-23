import N18.Radial.ChartTinyArchBacked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Credit
open TinyNative.Delta.Reserve

theorem relief_nn (c : ℚ) : 0 ≤ relief c := by
  rw [relief]
  exact Int.floor_nonneg.mpr (mul_nonneg (mul_nonneg (le_max_left ..) scale_rat.le) scale_rat.le)

theorem relief_le {c : ℚ} (hc : 0 ≤ c) : (relief c:ℝ) ≤ c*(TinyNative.Delta.scale:ℝ)*TinyNative.Delta.scale := by
  rw [relief,max_eq_right hc]
  exact_mod_cast Int.floor_le (c*(TinyNative.Delta.scale:ℚ)*TinyNative.Delta.scale)

theorem relief_fee {c : ℚ} (hc : 0 ≤ c) {es : List Event}
    (h : 0 < score c es) {x : ℝ} (hx : 0 ≤ x) :
    fee x es ≤ (toQ (score c es):ℝ)*x^2 + 2*x*c := by
  have hs := scale_pos
  have hy := mul_nonneg hs.le hx
  have hz : max 0 (0-relief c) * max 0 (0-relief c) ≤ score c es * 0 := by
    have := relief_nn c
    simp [max_eq_left (neg_nonpos.mpr this)]
  have a := backed (es := es.mergeSort (fun a b => a.p ≤ b.p)) h (le_refl (score c es))
    hz hy (by simpa only [Int.cast_zero] using hy)
  rw [flows,((List.mergeSort_perm _ _).map (surge _)).sum_eq] at a
  simp only [Int.cast_zero,zero_mul,sub_zero,zero_sub,add_zero] at a
  rw [fee,toQ_real]
  apply (div_le_iff₀ (pow_pos hs _)).mpr
  have q := mul_le_mul_of_nonneg_left (relief_le hc) hy
  unfold flows
  field_simp
  linarith only [a,q]

end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
