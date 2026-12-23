import N18.Radial.ChartTinyArchScaled

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Fleet
open TinyNative.Delta.Quick

theorem sum_list {α : Type} {vs : List α} {f g : α → ℚ}
    (h : ∀ z ∈ vs, f z ≤ g z) : (vs.map f).sum ≤ (vs.map g).sum := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h _ (List.mem_cons_self ..)) (ih (fun z hz => h _ (List.mem_cons_of_mem _ hz)))

theorem price4_add (x y : ℤ) : price4 (x+y) = price4 x + price4 y := by simp [price4,add_div]

theorem budget_bound (vs : List (ℚ × ℤ)) :
    Envelope.bound (vs.map standard) ≤ price4 (Quick.budget (vs.map adjust)) := by
  let ys := vs.map adjust
  let a := lo ys (100*cube)
  let b := hi ys 0
  have h₁ : (vs.map standard).foldl (fun x y => min x y.2) 100 = price3 a := by
    have h := lo_eq vs (100*cube)
    have hc : price3 (100*cube) = 100 := by
      rw [price3,Int.cast_mul,Int.cast_ofNat,mul_div_cancel_right₀ _ cube_q.ne']
    rw [hc] at h
    exact h.symm
  have h₂ : (vs.map standard).foldl (fun x y => max x y.2) 0 = price3 b := by
    have h := hi_eq vs 0
    rw [show price3 0 = 0 by simp [price3]] at h
    exact h.symm
  rw [Envelope.bound,h₁,h₂]
  change min _ _ ≤ price4 (min (radix*b) (radix*a+(ys.map fun z => z.1*(z.2-a)).sum))
  rw [price4_mono.map_min,price43,price4_add,price43,price4_sum]
  apply min_le_min le_rfl
  apply add_le_add le_rfl
  simp only [ys,List.map_map,Function.comp_def,standard,adjust,delta4]
  refine sum_list ?_
  intro z hz
  have ha : a ≤ z.2 := lo_le (List.mem_map.mpr ⟨z,hz,rfl⟩) (100*cube)
  exact mul_le_mul_of_nonneg_right (le_up z.1) (sub_nonneg.mpr (price3_mono ha))

theorem price4_up (x : ℤ) : price4 x ≤ rat (upDiv x cube) := by
  rw [price4,rat]
  change _ ≤ (_:ℚ)/(radix:ℚ)
  rw [mul_comm (radix:ℚ),← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ cube_q).mpr (by
    exact_mod_cast upDiv_ge x cube_pos)) radix_q.le

end Fleet

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
