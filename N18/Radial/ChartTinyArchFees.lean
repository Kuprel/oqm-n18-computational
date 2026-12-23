import N18.Radial.ChartTinyArchTicket

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


def rate (j : Bid) (L : ℝ) := ((toQ j.b:ℝ) - toQ j.a)/L

theorem rate_pos {j : Bid} {L : ℝ} (hj : j.a < j.b) (hL : 0 < L) : 0 < rate j L := by
  rw [rate,toQ_real,toQ_real]
  exact div_pos (sub_pos.mpr (div_lt_div_of_pos_right (by exact_mod_cast hj) scale_pos)) hL

theorem paid {j : Bid} {L H : ℝ} (hj : j.a < j.b) (hL : 0 < L)
    {v : ℚ} (hv : H*L ≤ (v:ℝ)) (x : ℝ) :
    H * gain (x-(toQ j.a:ℝ)) (rate j L) L ≤ fee x (j.entries v) := by
  have hs := scale_pos
  have hd : (0:ℝ) < (j.b:ℝ)-j.a := sub_pos.mpr (by exact_mod_cast hj)
  have e : x-(toQ j.a:ℝ) - rate j L * L = x-(toQ j.b:ℝ) := by
    rw [rate,div_mul_cancel₀ _ hL.ne']; ring
  rw [fee_eq,gain,if_neg (rate_pos hj hL).ne',e]
  change H * (delta j x / rate j L) ≤ _
  calc
    _ = H*L*(TinyNative.Delta.scale:ℝ)^2/((j.b:ℝ)-j.a) * delta j x / (TinyNative.Delta.scale:ℝ) := by
      rw [rate,toQ_real,toQ_real,← sub_div]
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hs.le
      exact mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) hd.le).trans
          (density_le j v)) (delta_nn hj x)

theorem fee_nonneg {j : Bid} (hj : j.a < j.b) {v : ℚ} (hv : 0 ≤ v) (x : ℝ) :
    0 ≤ fee x (j.entries v) := by
  have h := paid hj (L := 1) zero_lt_one (H := 0) (v := v) (by simpa) x
  rwa [zero_mul] at h

@[simp] theorem fee_nil (x : ℝ) : fee x [] = 0 := by simp [fee,flows]

theorem fee_append (x : ℝ) (as bs : List Event) :
    fee x (as ++ bs) = fee x as + fee x bs := by
  simp [fee,flows,List.sum_append,add_div]

theorem fee_flatMap {I : Type} (x : ℝ) (l : List I) (f : I → List Event) :
    fee x (l.flatMap f) = (l.map fun i => fee x (f i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [fee_append,ih]

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
