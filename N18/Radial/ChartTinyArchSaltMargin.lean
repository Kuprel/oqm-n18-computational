import N18.Radial.ChartTinyDeltaSalt
import N18.Radial.ChartTinyArchShorePrice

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

def edge (k : Fin 22) : ℝ := Salt.shift k

def bend (k : Fin 22) : ℝ := Salt.slope k

def toll (k : Fin 22) : ℝ := Salt.fee k

def factor (k : Fin 22) := edge k + 3/2 * (edge k)^2

theorem margin (k : Fin 22) :
    0 ≤ edge k ∧ 0 ≤ bend k ∧ bend k ≤ 1/4 ∧
    0 ≤ toll k ∧ toll k ≤ 1/4 ∧ factor k ^ 2 ≤ 4 * bend k * toll k := by
  unfold factor edge bend toll Salt.shift Salt.slope Salt.fee
  split_ifs <;> norm_num

theorem young (k : Fin 22) (t : ℝ) : factor k * t ≤ bend k * t^2 + toll k := by
  obtain ⟨_,h,_,hu,_,e⟩ := margin k
  rcases h.eq_or_lt with h|h
  · rw [← h] at e ⊢
    have hf : factor k = 0 := by nlinarith only [e]
    rw [hf,zero_mul,zero_mul,zero_add]
    exact hu
  apply (mul_le_mul_iff_right₀ h).mp
  nlinarith only [sq_nonneg (2*bend k*t-factor k),e]

def curve (x : ℝ) := x^2 * (3-x^2) / 2

theorem curve_sq (x : ℝ) : curve x ≤ 3/2*x^2 := by
  unfold curve
  nlinarith only [sq_nonneg (x^2)]

theorem curve_le (x : ℝ) : curve x ≤ |x| := by
  unfold curve
  rw [← sq_abs x]
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (1-|x|)) (abs_nonneg x))
    (add_nonneg (abs_nonneg x) (show (0:ℝ) ≤ 2 by norm_num))]

theorem curve_nn {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ curve x := by
  have h : x^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)

end Signed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
