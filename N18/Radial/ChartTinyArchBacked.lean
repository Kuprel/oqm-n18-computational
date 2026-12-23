import N18.Radial.ChartTinyArchFuture

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Credit
open TinyNative.Delta.Reserve

set_option maxHeartbeats 1200000 in
theorem backed {c : ℤ} {es : List Event} {p d m b r u : ℤ}
    (h : 0 < Reserve.search c es p d m b r) (g : Reserve.search c es p d m b r ≤ u)
    (hb : max 0 (m-c)*max 0 (m-c) ≤ u*b)
    {x : ℝ} (hx : 0 ≤ x) (hp : (p:ℝ) ≤ x) :
    2*x*((m:ℝ)-c)-b + (d:ℝ)*(x-p)^2 + flows x es ≤ (u:ℝ)*x^2 := by
  have hu : (0:ℝ) < u := by exact_mod_cast h.trans_le g
  induction es generalizing p d m b r with
  | nil =>
    rw [Reserve.search] at h
    have hd : d = 0 := by split at h <;> omega
    simp only [hd,Int.cast_zero,zero_mul,add_zero,flows,List.map_nil,List.sum_nil]
    exact clear_cost hu hx (le_max_right 0 _) (by exact_mod_cast hb)
  | cons e es ih =>
    rw [Reserve.search] at h g
    split at h
    case isFalse => omega
    rename_i he
    rw [if_pos he] at g
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨_,_⟩,hs⟩,ht⟩ := he
    have hg := (reserve_bound h).trans g
    have hst := (le_max_right ..).trans hg
    have ha := paid_jump hs ((le_max_left ..).trans hst)
    have hy := paid_jump ht ((le_max_right ..).trans hst)
    rw [show flows x (e::es) = surge x e + flows x es by simp [flows],surge]
    rcases le_or_gt (e.p:ℝ) x with hz|hz
    · rw [max_eq_right (sub_nonneg.mpr hz)]
      have hz' := ih h g hy hz
      push_cast at hz'
      linarith only [hz']
    rw [max_eq_left (sub_nonpos.mpr hz.le),future_zero h hz.le]
    simp only [sq,mul_zero,add_zero]
    have z := clear_band (b := (b:ℝ)) hu hx hp hz (le_max_right 0 ((m:ℝ)-c))
      (le_max_right 0 ((m:ℝ)+d*((e.p:ℝ)-p)-c)) (by exact_mod_cast hb)
      (by exact_mod_cast ha) (by exact_mod_cast hy)
    simpa only [sq] using z

end Credit

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
