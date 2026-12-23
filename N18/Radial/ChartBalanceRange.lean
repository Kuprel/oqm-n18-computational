import N18.Radial.ChartBalancePassed

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


abbrev Samples := Arc (Sample Interval)

def checkEnds (C : Context) (V : Samples) (a b : ℚ) :=
  passed C a a V && passed C b b V

def rangeTest (C : Context) (V : Samples) : ℕ → ℚ → ℚ → Bool
  | 0,a,b => checkEnds C V a b && passed C a b V
  | n+1,a,b => checkEnds C V a b &&
      (passed C a b V || (rangeTest C V n a ((a+b)/2) && rangeTest C V n ((a+b)/2) b))

variable {C : Context} {t x r z k : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (C.low:ℝ) C.high)
    (h0 : 0 ≤ z) (hr : |r| ≤ 1) (hg : gram x z r ≤ 0)
    {V : Samples} (v : Sample.Fits V t (Sample.atX C x))

include ht hz h0 hr hg v

theorem polar_span {a b : ℚ} (l : checkEnds C V a b = true) (m : passed C a b V = true)
    (hk : k ∈ Icc (a:ℝ) b) : (C.target:ℝ) ≤ C.polar k k x z r := by
  obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp l
  exact C.polar_lower a b _ _ _ (passed_ok p ht v hz h0 hr hg)
    (passed_ok m ht v hz h0 hr hg) (passed_ok q ht v hz h0 hr hg) hk

theorem rangeTest_ok {a b : ℚ} {n : ℕ} (p : rangeTest C V n a b = true)
    (hk : k ∈ Icc (a:ℝ) b) : (C.target:ℝ) ≤ C.polar k k x z r := by
  induction n generalizing a b with
  | zero =>
    rw [rangeTest,Bool.and_eq_true] at p
    exact polar_span ht hz h0 hr hg v p.1 p.2 hk
  | succ n ih =>
    rw [rangeTest,Bool.and_eq_true,Bool.or_eq_true,Bool.and_eq_true] at p
    rcases p with ⟨l,m|⟨m,u⟩⟩
    · exact polar_span ht hz h0 hr hg v l m hk
    rcases le_total k (((a+b)/2:ℚ):ℝ) with e|e
    · exact ih m ⟨hk.1,e⟩
    · exact ih u ⟨e,hk.2⟩

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
