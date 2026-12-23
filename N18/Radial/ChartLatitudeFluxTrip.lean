import N18.Radial.ChartLatitudeFluxPath

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

def tick (a h : ℝ) (j : ℕ) := a+(j:ℝ)*h

theorem tick_step (a h : ℝ) (j : ℕ) :
    tick a h (j+1) = tick a h j + h := by
  simp only [tick,Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem Travel.divide {K : Bank.Rates} {T : Tilt} {D E : Rotation}
    {a h : ℝ} {n : ℕ} {v : ℕ → Axis → ℝ}
    (ha : -T.c ≤ a) (hb : tick a h (n+1) ≤ T.c) (hh : 0 ≤ h)
    (hd : track T a = D.h) (he : track T (tick a h (n+1)) = E.h)
    (d : 0 < D.w) (e : 0 < E.w) (f : D.ε = 1) (g : E.ε = 1)
    (s : ∀ j < n+1, Travel K T (track T (tick a h j)) (track T (tick a h (j+1))) (v j)) :
    Transit K D E (fun i => h/(1-T.c^2) * ∑ j ∈ Finset.range (n+1), v j i) := by
  induction n generalizing E with
  | zero =>
    have h₀ : tick a h 0 = a := by simp [tick]
    have h₁ : tick a h 1 - a = h := by simp [tick]
    have hs := s 0 (by decide)
    rw [h₀] at hs
    have p := hs D E a (tick a h 1) ha hb (by linarith only [h₁,hh]) hd he
      hd.le he.ge d e f g
    simpa only [h₁,Nat.zero_add,Finset.sum_range_one] using p
  | succ n ih =>
    have hl : a ≤ tick a h (n+1) :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) hh)
    have hr : tick a h (n+1) ≤ tick a h (n+1+1) := by
      rw [tick_step a h (n+1)]
      exact le_add_of_nonneg_right hh
    have hx := track_mono ha hl
    have hy := track_mono (ha.trans hl) hr
    have h₀ := lt_min d e
    obtain ⟨M,hm,hw,hε⟩ := between_axes (D:=D) (E:=E) h₀
      (min_le_left ..) (min_le_right ..) ⟨hd.ge.trans hx,hy.trans he.le⟩
    have dm := h₀.trans_le hw
    have em := hε.trans f
    have p := ih (hr.trans hb) hm.symm dm em (fun j hj => s j (by omega))
    have q := s (n+1) (by omega) M E _ _ (ha.trans hl) hb hr hm.symm he
      hm.ge he.ge dm e em g
    refine (p.join q).widen fun i => le_of_eq ?_
    rw [Finset.sum_range_succ _ (n+1),tick_step a h (n+1),add_sub_cancel_left,mul_add]

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
