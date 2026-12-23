import N18.Radial.ChartTinyArchPierHeight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Berth

def settle (D : TinyNative.Key → TinyNative.Node) (e : Envelope) (p : Values) (l : ℚ) :=
  Pier.slope (coins D e p) l

theorem radial_eq (e : Envelope) (p : Values) :
    Pier.radial (coins Native.table e p) = TinyNative.Delta.radial Native.table e p := by
  simp only [Pier.radial,coins,TinyNative.Delta.radial,List.map_map,Function.comp_def]

theorem settle_price {e : Envelope} {R : Frame} (h : Encloses e true true R)
    (hR : Interior R) {p : Values} (hp : Grounded p)
    {l : ℚ} (hl : (l:ℝ) ≤ Hats.height R) :
    bill mark (vector p) (northTag R) ≤ (settle Native.table e p l:ℝ) * Hats.height R := by
  have hr := h.radial_price hR hp
  simp only [settle,Pier.slope,radial_eq]
  split
  · next f =>
    rw [Rat.cast_min,min_mul_of_nonneg _ _ (show 0 ≤ Hats.height R from abs_nonneg _)]
    refine le_min hr ?_
    rw [Rat.cast_add,Rat.cast_max,Rat.cast_zero,Rat.cast_div,add_mul,← sub_le_iff_le_add']
    refine (shift_upper h hR p _).trans ?_
    have z : (0:ℝ) < l := by exact_mod_cast f
    exact ((div_le_iff₀ z).mp (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left hl (le_max_left ..))
  exact hr

end Berth
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
