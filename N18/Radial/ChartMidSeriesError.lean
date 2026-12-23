import N18.Radial.ChartMidWaveBound
import N18.Radial.ChartMidPrice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Cosine
open N18.Radial.MidCalc Real

def second : ℕ → Power.P → ℚ
  | _,[] => 0
  | n,b::p => |b| * n^2 + second (n+1) p

def units (p : Power.P) := p.map Fixed.Circle.round

theorem single_error {x : ℤ} {t k : ℝ} (h : Near x (cos t) k)
    (hx : |real x| ≤ 1) (hk : k ≤ 1000000)
    (p : Power.P) (n : ℕ) (hn : n + p.length ≤ 81) :
    Near (MidCalc.single x (units p) (wave x n) (wave x (n+1))) (series t n p)
      (p.length*3 + (second n p:ℝ)*(1+k)) := by
  induction p generalizing n with
  | nil => simp [Near,units,series,second,MidCalc.single]
  | cons b p ih =>
    rw [units,List.map_cons,MidCalc.single,← wave_step,series,second]
    have u := (MidCalc.rounded b).mul (MidCalc.wave_error h hx n)
      (le_refl |(b:ℝ)|) (MidCalc.wave_bound h hx hk (show n ≤ 81 by omega))
    have v := ih (n+1) (by simp at hn; omega)
    simp only [List.length_cons,Nat.cast_succ,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,
      Rat.cast_pow,Rat.cast_natCast,Int.cast_natCast]
    have e := u.add v
    rw [Nat.cast_add,Nat.cast_one] at e
    exact e.mono (by linarith)

end Cosine

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
