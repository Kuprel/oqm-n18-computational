import N18.Radial.ChartMidMeridianHarborBounds

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1150000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

namespace Harbor

def score (z : Window) (u : ℚ) := z.low+z.high+(z.low-z.high)*u

def spread (P : PatchBox) (z : Window) :=
  let x := P.hi*P.large
  max 0 (max (score z (P.lo*P.small)) (score z x) / (1-x^2))

def valid (P : PatchBox) :=
  decide (0 ≤ P.lo ∧ 0 < P.small ∧ P.hi*P.large < 1)

variable {P : PatchBox} {T : Tilt}

theorem score_bound (h : P.contains T) (hv : valid P = true) (z : Window) :
    (z.low:ℝ)+z.high+(z.low-z.high:ℝ)*(T.t*T.c) ≤
      (spread P z:ℝ)*(1-(T.t*T.c)^2) := by
  obtain ⟨h₀,h₁,h₂⟩ := of_decide_eq_true hv
  have l : (P.lo:ℝ)*P.small ≤ T.t*T.c :=
    mul_le_mul h.1.1 h.2.1 (Rat.cast_nonneg.mpr h₁.le) T.tilt.1
  have r : T.t*T.c ≤ (P.hi:ℝ)*P.large :=
    mul_le_mul h.1.2 h.2.2 T.bias.1 (T.tilt.1.trans h.1.2)
  have a : 0 ≤ T.t*T.c := mul_nonneg T.tilt.1 T.bias.1
  have b : (P.hi:ℝ)*P.large < 1 := by exact_mod_cast h₂
  have d : 0 < 1-((P.hi:ℝ)*P.large)^2 := by
    nlinarith only [a.trans r,b]
  have hq : 0 ≤ (spread P z:ℝ) := Rat.cast_nonneg.mpr (le_max_left ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_left₀ a r 2) 1) hq)
  let u := max (score z (P.lo*P.small)) (score z (P.hi*P.large))
  have e : (u:ℝ) ≤ (spread P z:ℝ)*(1-((P.hi:ℝ)*P.large)^2) := by
    apply (div_le_iff₀ d).mp
    have p : u / (1-(P.hi*P.large)^2) ≤ spread P z := le_max_right ..
    exact_mod_cast p
  refine le_trans ?_ e
  dsimp only [u,score]
  push_cast
  rcases le_total (z.low:ℝ) z.high with c|c
  · exact le_max_of_le_left (add_le_add le_rfl (mul_le_mul_of_nonpos_left l
      (sub_nonpos.mpr c)))
  exact le_max_of_le_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left r
    (sub_nonneg.mpr c)))

theorem shift_bound (h : P.contains T) (hv : valid P = true) (z : Window) :
    (z.low:ℝ) * (T.t - (T.starRotation false).h) +
      z.high * ((T.starRotation true).h - T.t) ≤
      T.c * ((spread P z:ℝ) * (1+(P.lo:ℝ)^2-2*P.lo*T.t)) := by
  let u := (z.low:ℝ)+z.high+((z.low:ℝ)-z.high)*(T.t*T.c)
  have d : 0 < 1-(T.t*T.c)^2 := by
    have m := mul_pos (T.den_pos false) (T.den_pos true)
    norm_num [Tilt.den,sign] at m
    linarith only [m]
  have e : (z.low:ℝ) * (T.t - (T.starRotation false).h) +
      z.high * ((T.starRotation true).h - T.t) =
      T.c * (u / (1-(T.t*T.c)^2) * (1-T.t^2)) := by
    simp only [Tilt.starRotation,u]
    have p := (T.den_pos false).ne'
    have q := (T.den_pos true).ne'
    rw [show 1-(T.t*T.c)^2 = T.den false * T.den true by norm_num [Tilt.den,sign]; ring]
    field_simp
    norm_num [Tilt.den,sign]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((div_le_iff₀ d).mpr (score_bound h hv z))
    (by nlinarith only [sq_nonneg (T.t-(P.lo:ℝ))])
    (by rw [← T.s_sq];exact sq_nonneg _) (Rat.cast_nonneg.mpr (le_max_left ..))) T.bias.1

end Harbor
end Ledger
end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
