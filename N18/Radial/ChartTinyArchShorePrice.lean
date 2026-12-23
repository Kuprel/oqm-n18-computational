import N18.Radial.ChartTinyArchShoreLink

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace ShoreBound
open Arch.Orbit Cap.FastCheck

theorem bound_price (v : ℚ) {K : Bank.Rates} {U W : Cells}
    (h : ∀ i j, K i j ≤ actual U i j) (m : ∀ i j, averaged K i j ≤ actual W i j) (i j : Axis) :
    rule v K i j ≤ actual (Shore.board v Native.table U W).read i j := by
  simp only [rule,Shore.board,TinyNative.Index.read,Pole.Native.get_eq,actual]
  split
  · have nn (i : Axis) : w (Skewed.radius v i.1) i.2.2 ∈ Icc (0:ℝ) 1 := by
      have g := weight_ok (Skewed.amount_nn v (Native.table i.1).l) i.2.2
      exact ⟨Rat.cast_nonneg.mpr g.1,by unfold w Skewed.radius; exact_mod_cast g.2⟩
    have q := mul_nonneg (nn i).1 (nn j).1
    have p := (mul_le_mul (nn i).2 (nn j).2 (nn j).1 zero_le_one).trans_eq (one_mul _)
    simp only [mild,Skewed.roof,Shore.value,Shore.degree,Rat.cast_max,Rat.cast_div,Rat.cast_add,
      Rat.cast_sub,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat]
    exact max_le_max (h _ _) (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (h _ _) (add_nonneg zero_le_one q))
        (mul_le_mul_of_nonneg_left (h _ _) (sub_nonneg.mpr p))) (by norm_num))
  exact m i j

end ShoreBound

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
