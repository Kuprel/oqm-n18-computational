import N18.Radial.ChartTinyArchSaltRule

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Signed
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Arch.Orbit Cap.FastCheck

theorem share_in (i j : Fin 3) : Arch.Orbit.share i j ∈ Icc (-1:ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [Arch.Orbit.share]

theorem floor_in (k l : Fin 22) (i j : Fin 3) :
    floorAt k l i j ∈ Icc (-1:ℝ) 1 := by
  have h (i : Fin 3) : w 0 i ∈ Icc (0:ℝ) 1 := by
    unfold w
    have hh := weight_ok (le_refl (0:ℚ)) i
    exact ⟨Rat.cast_nonneg.mpr hh.1, by exact_mod_cast hh.2⟩
  have p := (mul_le_mul (h i).2 (h j).2 (h j).1 zero_le_one).trans_eq (one_mul _)
  have n := mul_nonneg (h i).1 (h j).1
  have e (k : Fin 22) (j : Fin 3) : bend k * j.val / 2 ∈ Icc (0:ℝ) (1/4) := by
    have a := margin k
    have x : (j.val:ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
    have y := mul_le_mul a.2.2.1 x (by positivity) (by norm_num)
    exact ⟨div_nonneg (mul_nonneg a.2.1 (by positivity)) (by norm_num),by linarith only [y]⟩
  have hm := le_max_left (toll k) (toll l)
  have ht := max_le (margin k).2.2.2.2.1 (margin l).2.2.2.2.1
  rw [floorAt]
  constructor
  · linarith only [n,ht,(e k j).2,(e l i).2]
  linarith only [p,hm,(margin k).2.2.2.1,(e k j).1,(e l i).1]

theorem mix_le {a b c d p : ℝ} (ha : a ≤ c) (hb : b ≤ d) (hp : p ∈ Icc (-1:ℝ) 1) :
    mix a b p ≤ mix c d p :=
  div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ha (by linarith only [hp.1]))
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp.2))) (by norm_num)

theorem rule_nn {K : Bank.Rates} (h : ∀ i j, 0 ≤ K i j) (i j : Axis) :
    0 ≤ rule K i j := by
  rw [rule]
  split
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (mix_le (h _ _) (h _ _) (share_in ..))
    simp [mix]
  exact averaged_nn h i j

theorem bound_price {K : Bank.Rates} {U W : TinyNative.Cells}
    (h : ∀ i j, K i j ≤ actual U i j) (m : ∀ i j, averaged K i j ≤ actual W i j) (i j : Axis) :
    rule K i j ≤ actual (Salt.board U W).read i j := by
  simp only [rule,Salt.board,TinyNative.Index.read,Pole.Native.get_eq,actual]
  split
  · simp only [mild,envelope,Salt.value,Salt.frac,TinyNative.Delta.Orbit.share,
      Rat.cast_max,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,
      Rat.cast_ofNat,Rat.cast_natCast]
    exact max_le_max (mix_le (h _ _) (h _ _) (floor_in ..))
      (mix_le (h _ _) (h _ _) (share_in ..))
  exact m i j

end Signed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
