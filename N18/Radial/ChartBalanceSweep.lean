import N18.Radial.ChartBalanceRange

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


def sweep (C : Context) : List ℕ → Sample SeriesData → Bool
  | [],V => rangeTest C V.arc 10 0 1
  | k::ks,V => rangeTest C V.arc 10 0 1 ||
      (sweep C ks (V.refine false k) && sweep C ks (V.refine true k))

theorem sweep_ok {C : Context} {t x r z k : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (C.low:ℝ) C.high)
    (h0 : 0 ≤ z) (hr : |r| ≤ 1) (hg : gram x z r ≤ 0)
    {V : Sample SeriesData} (v : V.Encodes t (Sample.atX C x))
    {ks : List ℕ} (p : sweep C ks V = true)
    (hk : k ∈ Icc (0:ℝ) 1) : (C.target:ℝ) ≤ C.polar k k x z r := by
  have hh : k ∈ Icc ((0:ℚ):ℝ) ((1:ℚ):ℝ) := by simpa using hk
  induction ks generalizing V t with
  | nil =>
    rw [sweep] at p
    exact rangeTest_ok ht hz h0 hr hg (v.fits ht) p hh
  | cons i ks ih =>
    rw [sweep,Bool.or_eq_true,Bool.and_eq_true] at p
    rcases p with f|⟨l,u⟩
    · exact rangeTest_ok ht hz h0 hr hg (v.fits ht) f hh
    obtain ⟨b,he⟩ := choose_zoom ht
    cases b
    · exact ih he (v.refine _ _ he) l
    · exact ih he (v.refine _ _ he) u

def depth : List ℕ := [80,80,75,60,46,36,26,20,16,13,11,10,9,8,8,8,8,8]

def oneTest (C : Context) :=
  sweep C depth (seed C false) && sweep C depth (seed C true)

theorem oneTest_ok {C : Context} (hd : (C.d:ℝ) ∈ Ico (0:ℝ) 1)
    (hm : 0 ≤ C.margin) (hl : 0 ≤ C.low)
    (h : oneTest C = true) : C.One := by
  rw [oneTest,Bool.and_eq_true] at h
  apply Context.one_of_polar hd hm
  intro k hk z hz x r hx hr hg _
  have h0 := (show 0 ≤ (C.low:ℝ) by exact_mod_cast hl).trans hz.1
  rcases le_total 0 x with e|e
  · exact sweep_ok ⟨e,(abs_le.mp hx).2⟩ hz h0 hr hg (seed_ok C false x) h.1 hk
  · have ht : -x ∈ Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr e,by linarith only [(abs_le.mp hx).1]⟩
    have y := seed_ok C true (-x)
    rw [show halfArg true (-x) = x by simp [halfArg]] at y
    exact sweep_ok ht hz h0 hr hg y h.2 hk

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
