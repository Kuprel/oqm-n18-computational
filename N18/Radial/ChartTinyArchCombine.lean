import N18.Radial.ChartTinyArchBandLocate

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

open Finset

theorem combine {m D w u q r b : Axis → ℝ} {t e : ℝ}
    (ht : 0 ≤ t) (he : 0 ≤ e) (eq : ∑ i, u i * m i = t)
    (hq : ∑ i, q i * m i ≤ 27/2000)
    (hr : (∑ i, r i)*t^2 + 2*t*e*(27/2000) ≤ t^2)
    (h : ∀ i, D i*m i^2 + 2*t*(u i-e*q i)*m i ≤ w i*b i + r i*t^2) :
    (∑ i, D i*m i^2) + t^2 ≤ ∑ i, w i*b i := by
  have g := sum_le_sum (s := (Finset.univ : Finset Axis)) (fun i _ => h i)
  have hx : (∑ i, 2*t*(u i-e*q i)*m i) =
      2*t*t-2*t*e*(∑ i, q i * m i) := by
    have hz : (∑ i, 2*t*(u i-e*q i)*m i) =
        2*t*(∑ i, u i*m i) - 2*t*e*(∑ i, q i*m i) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hz,eq]
  rw [sum_add_distrib,sum_add_distrib,hx,← sum_mul] at g
  linarith only [g,hr,
    mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) he)]

theorem costs {K : Bank.Rates} {A : Set Table} {d : Table → ℝ}
    (ha : Obstruction K d A) {c : Values} (hc : ∀ i, 0 ≤ vector c i) :
    ∑ i : Axis, sizeFee true i.1 * Credit.residual (Cap.twin (masses A)) (vector c) i ≤
      27/2000 := by
  have hs := (Cap.sum_twin (f := fun j => sizeFee true j.1) (fun _ => rfl)
    (masses A)).trans_le (ha.size_cut true)
  refine le_trans (sum_le_sum ?_) hs
  intro i _
  refine mul_le_mul_of_nonneg_left (max_le ?_ (sub_le_self _ (hc _))) ?_
  · rw [← Cap.mid_total]; exact integral_nonneg (Cap.mid_nn i)
  have ht : ∀ k, 0 ≤ (catalogue k).m := by decide +kernel
  have h₀ : (0:ℝ) ≤ (catalogue i.1).m := Rat.cast_nonneg.mpr (ht _)
  unfold sizeFee
  split
  · rw [if_pos rfl]
    exact div_nonneg (le_min (div_nonneg h₀ (by norm_num)) (by norm_num)) (by norm_num)
  exact le_rfl

theorem symmetric {c : Values} {A : Set Table} (i : Axis) :
    Credit.residual (Cap.twin (masses A)) (vector c) (Cap.swap i) =
      Credit.residual (Cap.twin (masses A)) (vector c) i := by
  unfold Credit.residual Cap.twin
  rw [Cap.swap_swap,symm,add_comm]

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
