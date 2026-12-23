import N18.Radial.ChartMidSeriesError

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Cosine
open N18.Radial.MidCalc Real

def padded (p : Power.P) : Power.P := p ++ List.replicate (80-p.length) 0

def weights (p : Power.P) := units (padded p)

def allowed (p : Power.P) : Bool :=
  decide (p.length ≤ 80 ∧ size p ≤ 4 ∧ second 0 p ≤ 512)

theorem padded_length {p : Power.P} (h : p.length ≤ 80) : (padded p).length = 80 := by
  simp only [padded,List.length_append,List.length_replicate]
  omega

theorem weights_length {p : Power.P} (h : allowed p) : (weights p).length = 80 := by
  simp only [weights,units,List.length_map,padded_length (of_decide_eq_true h).1]

theorem series_zero (t : ℝ) (n : ℤ) (k : ℕ) :
    series t n (List.replicate k 0) = 0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,series,ih]

theorem series_pad (t : ℝ) (n : ℤ) (p : Power.P) (k : ℕ) :
    series t n (p ++ List.replicate k 0) = series t n p := by
  induction p generalizing n with
  | nil => exact series_zero t n k
  | cons a p ih => simp [series,ih]

theorem second_zero (n k : ℕ) : second n (List.replicate k 0) = 0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,second,ih]

theorem second_pad (n : ℕ) (p : Power.P) (k : ℕ) :
    second n (p ++ List.replicate k 0) = second n p := by
  induction p generalizing n with
  | nil => exact second_zero n k
  | cons a p ih => simp [second,ih]

theorem weight_error {x : ℤ} {t : ℝ} (h : Near x (cos t) 64)
    {p : Power.P} (hp : allowed p) :
    Near (MidCalc.single (clamp x) (weights p) (MidCalc.wave (clamp x) 0)
      (MidCalc.wave (clamp x) 1)) (series t 0 p) 34000 := by
  have hl := padded_length (of_decide_eq_true hp).1
  have hs : (second 0 p:ℝ) ≤ 512 := by exact_mod_cast (of_decide_eq_true hp).2.2
  have e := single_error (h.clamp (abs_cos_le_one t)) (clamp_ok x)
    (by norm_num) (padded p) 0 (by omega)
  rw [hl,padded,series_pad,second_pad,Nat.cast_zero] at e
  exact e.mono (by norm_num;linarith only [hs])

end Cosine

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
