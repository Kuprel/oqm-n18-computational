import N18.Radial.ChartTinyArchSecure
import N18.Radial.ChartTinyDeltaBand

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

set_option maxHeartbeats 900000 in
theorem normalize {w d v z : ℤ} {W D V c a m B x : ℝ}
    (hw : 0 ≤ w) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hc : (w:ℝ) ≤ W*TinyNative.Delta.scale) (he : D*TinyNative.Delta.scale ≤ d) (hf : V*TinyNative.Delta.scale ≤ v)
    (hg : c ≤ a*TinyNative.Delta.scale*TinyNative.Delta.scale) (hb : 0 ≤ B) (hx : 0 ≤ x)
    (g : Hedge w d v z (TinyNative.Delta.scale*x) (max 0 (m*TinyNative.Delta.scale^2-c))
      (max 0 (m*TinyNative.Delta.scale^2-c)) (B*TinyNative.Delta.scale^3)) :
    D * (max 0 (m-a))^2 + 2*x*V*max 0 (m-a) ≤ W*B + (toQ z:ℝ)*x^2 := by
  let n := max 0 (m-a)
  have hs := scale_pos
  have hn : 0 ≤ n := le_max_left ..
  have hw' : (0:ℝ) ≤ w := by exact_mod_cast hw
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd
  have hv' : (0:ℝ) ≤ v := by exact_mod_cast hv
  have h : n*TinyNative.Delta.scale^2 ≤ max 0 (m*TinyNative.Delta.scale^2-c) := by
    rw [show n = max 0 (m-a) from rfl,max_mul_of_nonneg _ _ (sq_nonneg _),zero_mul]
    exact max_le_max le_rfl (by linarith only [hg])
  have g' := widen hd' (mul_nonneg (mul_nonneg hv' hs.le) (mul_nonneg hs.le hx))
    (mul_nonneg hw' hs.le) (mul_nonneg hn (sq_nonneg _)) h le_rfl g
  unfold safe at g'
  rw [toQ_real]
  change D * n^2 + 2*x*V*n ≤ _
  apply le_of_mul_le_mul_right _ (pow_pos hs 5)
  rw [add_mul (W*B),mul_assoc ((z:ℝ)/TinyNative.Delta.scale)]
  have eq : (z:ℝ)/TinyNative.Delta.scale * (x^2*(TinyNative.Delta.scale:ℝ)^5) = z*x^2*(TinyNative.Delta.scale:ℝ)^4 := by
    field_simp
  rw [eq]
  linarith only [g',
    mul_le_mul_of_nonneg_right hc (show 0 ≤ B*(TinyNative.Delta.scale:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_right he (show 0 ≤ n^2*(TinyNative.Delta.scale:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_right hf (show 0 ≤ n*x*(TinyNative.Delta.scale:ℝ)^4 by positivity)]

theorem rounded {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ (x*TinyNative.Delta.scale).floor ∧ (((x*TinyNative.Delta.scale).floor:ℤ):ℝ) ≤ (x:ℝ)*TinyNative.Delta.scale :=
  ⟨Int.floor_nonneg.mpr (mul_nonneg hx scale_rat.le),by exact_mod_cast Int.floor_le (x*TinyNative.Delta.scale)⟩

theorem clipped (x : ℚ) :
    0 ≤ Rank.clip x ∧ (x:ℝ)*TinyNative.Delta.scale ≤ (Rank.clip x:ℝ) := by
  refine ⟨le_max_left ..,?_⟩
  have g : x*TinyNative.Delta.scale ≤ (Rank.clip x:ℚ) := by
    refine le_trans ?_ (Int.cast_le.mpr (le_max_right ..))
    rw [Int.cast_neg,le_neg]
    rw [← neg_mul]
    exact Int.floor_le _
  exact_mod_cast g

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
