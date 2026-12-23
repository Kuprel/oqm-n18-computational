import N18.Radial.ChartMidSpectrum

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Spectrum
open Real

variable {N M : ℕ} {f g : ℝ → ℝ} {i j : ℤ}

private theorem plus (a : |i| ≤ N) (b : |j| ≤ M) : |i+j| ≤ ↑(N+M) :=
  (abs_add_le _ _).trans (by rw [Nat.cast_add]; exact add_le_add a b)

private theorem minus (a : |i| ≤ N) (b : |j| ≤ M) : |i-j| ≤ ↑(N+M) :=
  (abs_sub _ _).trans (by rw [Nat.cast_add]; exact add_le_add a b)

theorem cc (a : |i| ≤ N) (b : |j| ≤ M) :
    Spectrum (N+M) (fun x => co i x * co j x) := by
  have h := ((cosine _ (minus a b)).sum (cosine _ (plus a b))).times (1/2)
  simpa only [co,Int.cast_sub,Int.cast_add,sub_mul,add_mul,← two_mul_cos_mul_cos,
    ← mul_assoc,show (1:ℝ)/2*2=1 by norm_num,one_mul] using h

theorem ss (a : |i| ≤ N) (b : |j| ≤ M) :
    Spectrum (N+M) (fun x => si i x * si j x) := by
  have h := ((cosine _ (minus a b)).diff (cosine _ (plus a b))).times (1/2)
  simpa only [si,co,Int.cast_sub,Int.cast_add,sub_mul,add_mul,← two_mul_sin_mul_sin,
    ← mul_assoc,show (1:ℝ)/2*2=1 by norm_num,one_mul] using h

theorem sc (a : |i| ≤ N) (b : |j| ≤ M) :
    Spectrum (N+M) (fun x => si i x * co j x) := by
  have h := ((sine _ (minus a b)).sum (sine _ (plus a b))).times (1/2)
  simpa only [si,co,Int.cast_sub,Int.cast_add,sub_mul,add_mul,← two_mul_sin_mul_cos,
    ← mul_assoc,show (1:ℝ)/2*2=1 by norm_num,one_mul] using h

theorem mul (a : Spectrum N f) (b : Spectrum M g) :
    Spectrum (N+M) (fun x => f x * g x) := by
  induction a with
  | sum _ _ h k => simpa only [add_mul] using h.sum k
  | times r _ h => simpa only [mul_assoc] using h.times r
  | cosine i hi =>
    induction b with
    | cosine j hj => exact cc hi hj
    | sine j hj => simpa only [Nat.add_comm M N,mul_comm (si j _)] using sc hj hi
    | sum _ _ h k => simpa only [mul_add] using h.sum k
    | times r _ h => simpa only [mul_left_comm r] using h.times r
  | sine i hi =>
    induction b with
    | cosine j hj => exact sc hi hj
    | sine j hj => exact ss hi hj
    | sum _ _ h k => simpa only [mul_add] using h.sum k
    | times r _ h => simpa only [mul_left_comm r] using h.times r

end Spectrum

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
