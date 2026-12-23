import N18.Radial.ChartTinyFocusSigned

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

open TinyNative.Delta TinyNative.Delta.Quick TinyNative.Delta.Shifted
open TinyNative.Delta.Shifted.Meter Arch.Fleet
set_option maxRecDepth 3000
set_option maxHeartbeats 650000

namespace Details

variable {α : Type} {xs : List α} {a : α → ℤ × ℤ} {b : α → ℚ × ℚ}

theorem billing_le (hf : ∀ x ∈ xs, (b x).1 ≤ rat (a x).1)
    (h : ∀ x ∈ xs, ((a x).2:ℚ) = (b x).2 * Meter.unit) :
    Envelope.bound (xs.map b) * ((Meter.unit:ℚ)*radix) ≤ (billing (xs.map a):ℚ) := by
  let lo := ((xs.map a).foldl (fun x y => min x y.2) (100 * Meter.unit))
  let u := ((xs.map b).foldl (fun x y => min x y.2) 100)
  have e : (lo:ℚ) = u * Meter.unit := Current.low unit_pos.le h (by simp [Meter.unit])
  have f := Current.high unit_pos.le h (i := 0) (j := 0) (by simp)
  rw [billing,Envelope.bound,min_mul_of_nonneg _ _ (mul_nonneg unit_pos.le radix_q.le),
    Int.cast_min]
  apply min_le_min
  · rw [Int.cast_mul,f,mul_assoc,← Meter.unit]
  rw [Int.cast_add,Int.cast_mul,add_mul,e,mul_assoc]
  apply add_le_add le_rfl
  simp only [List.map_map,Function.comp_def,Int.cast_list_sum]
  have sm (l : List ℚ) (z : ℚ) : l.sum * z = (l.map (· * z)).sum := by
    induction l <;> simp_all only [List.sum_nil,List.map_nil,zero_mul,List.sum_cons,
      List.map_cons,add_mul]
  rw [sm,List.map_map]
  refine sum_list ?_
  intro z hz
  have ha : lo ≤ (a z).2 := lo_le (List.mem_map.mpr ⟨z,hz,rfl⟩) (100*Meter.unit)
  have hb : (b z).1 * (radix:ℚ) ≤ (a z).1 := (le_div_iff₀ radix_q).mp (hf _ hz)
  change (b z).1 * ((b z).2 - u) * ((Meter.unit:ℚ)*radix) ≤
    (↑((a z).1 * ((a z).2 - lo)):ℚ)
  rw [Int.cast_mul,Int.cast_sub]
  refine le_trans (b := (b z).1 * (radix:ℚ) * ((a z).2 - (lo:ℚ))) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (Int.cast_le.mpr ha)))
  rw [e,h z hz]
  ring

theorem due_le (hf : ∀ x ∈ xs, (b x).1 ≤ rat (a x).1)
    (h : ∀ x ∈ xs, ((a x).2:ℚ) = (b x).2 * Meter.unit) :
    Envelope.bound (xs.map b) ≤ rat (upDiv (billing (xs.map a)) Meter.unit) := by
  refine (le_div_iff₀ radix_q).mpr ((mul_le_mul_iff_left₀ unit_pos).mp ?_)
  rw [mul_assoc,mul_comm (radix:ℚ)]
  refine (billing_le hf h).trans ?_
  exact_mod_cast upDiv_ge (billing (xs.map a)) (by exact_mod_cast unit_pos : 0 < Meter.unit)

end Details

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
