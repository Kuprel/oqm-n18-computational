import N18.Radial.ChartTinyArchSearch

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


theorem scale_pos : (0:ℝ) < (TinyNative.Delta.scale:ℝ) := by norm_num [TinyNative.Delta.scale]

theorem scale_rat : (0:ℚ) < (TinyNative.Delta.scale:ℚ) := by norm_num [TinyNative.Delta.scale]

theorem toQ_real (i : ℤ) : (toQ i:ℝ) = (i:ℝ)/TinyNative.Delta.scale := by simp [toQ]

theorem tickets (x y : ℚ) :
    let j := ticket x y
    j.a < j.b ∧ toQ j.a ≤ x ∧ toQ j.b ≤ y := by
  dsimp only [ticket,toQ]
  refine ⟨(min_le_left ..).trans_lt (by omega), (div_le_iff₀ scale_rat).mpr ?_,
    (div_le_iff₀ scale_rat).mpr (Int.floor_le _)⟩
  exact le_trans (Int.cast_le.mpr (min_le_right ..)) (Int.floor_le _)

theorem density_le (j : Bid) (v : ℚ) :
    (v:ℝ)*(TinyNative.Delta.scale:ℝ)^2 / ((j.b:ℝ)-j.a) ≤ j.density v := by
  suffices h : v*(TinyNative.Delta.scale:ℚ)^2 / ((j.b:ℚ)-j.a) ≤ (j.density v:ℚ) by exact_mod_cast h
  unfold Bid.density
  rw [Int.cast_neg,pow_two,← mul_assoc,neg_mul,neg_mul,neg_div]
  exact le_neg.mpr (Int.floor_le _)

def fee (x : ℝ) (es : List Event) :=
  flows ((TinyNative.Delta.scale:ℝ)*x) es / (TinyNative.Delta.scale:ℝ)^3

theorem fee_scheduled {es : List Event} (h : 0 < schedule es) (x : ℝ) :
    fee x es ≤ (toQ (schedule es):ℝ)*x^2 := by
  have hs := scale_pos
  rw [fee,toQ_real]
  refine (div_le_div_of_nonneg_right (scheduled h _) (by positivity)).trans_eq ?_
  field_simp

def delta (j : Bid) (x : ℝ) :=
  (max 0 (x-(toQ j.a:ℝ)))^2 - (max 0 (x-(toQ j.b:ℝ)))^2

theorem fee_eq (j : Bid) (v : ℚ) (x : ℝ) :
    fee x (j.entries v) = (j.density v:ℝ) * delta j x / (TinyNative.Delta.scale:ℝ) := by
  by_cases e : v = 0
  · simp [e,fee,flows,Bid.entries,Bid.density,show Rat.floor 0 = 0 from rfl]
  have hs := scale_pos
  have s (n : ℤ) : max 0 ((TinyNative.Delta.scale:ℝ)*x-n) = (TinyNative.Delta.scale:ℝ)*max 0 (x-(toQ n:ℝ)) := by
    rw [toQ_real,mul_max_of_nonneg _ _ hs.le,mul_zero,mul_sub,mul_div_cancel₀ _ hs.ne']
  simp only [fee,flows,Bid.entries,if_neg e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    surge,Int.cast_neg,s,delta]
  field_simp
  ring

theorem delta_nn {j : Bid} (hj : j.a < j.b) (x : ℝ) :
    0 ≤ delta j x := by
  have h : (toQ j.a:ℝ) ≤ toQ j.b := by
    rw [toQ_real,toQ_real]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj.le) scale_pos.le
  exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left ..)
    (max_le_max le_rfl (sub_le_sub_left h _)) 2)

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
