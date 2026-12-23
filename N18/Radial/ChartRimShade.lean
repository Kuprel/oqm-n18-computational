import N18.Radial.ChartRimScale
import N18.Radial.ChartTinyCrest

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Cap

theorem crest_shade {T : Tilt} (h : Near T) (s b : Bool) {l u : ℚ} {R : Frame}
    (hR : Interior R) (hz : Hats.height R ∈ Icc (l:ℝ) u) (hf : (rect T.rot R).1 ≤ u)
    (i : Axis) :
    mid i (tag s b R) ≤ (crest s b l u i.1:ℝ)*(wave i (rect T.rot R).2 + allowance u) := by
  rw [mid_eq i s b hR]
  have hn : 0 ≤ shape i.2.2 (Phase.x R^2) := by
    rw [← longitude_eq,← mul_div_cancel₀ (longitude R) Real.pi_pos.ne',← wave_eq i]
    exact wave_nn _ _
  exact mul_le_mul (crest_ok _ _ hz _) (wave_bound h R i hz.2 hf) hn
    (by exact_mod_cast crest_nn ..)

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
