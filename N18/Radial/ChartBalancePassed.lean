import N18.Radial.ChartBalanceGuide

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


def rows (C : Context) (a b : ℚ) (V : Arc (Sample Interval)) :=
  let f := entry C a b
  Arc.mk (f V.lo) (f V.mid) (f V.hi)

def passed (C : Context) (a b : ℚ) (V : Arc (Sample Interval)) :=
  Entry.prove (rows C a b V) (levelLo C) (levelHi C)

theorem entry_ok {C : Context} {a b : ℚ} {A : Sample Interval} {s : Sample ℝ}
    (h : A.Holds s) {j : ℤ}
    (p : (entry C a b A).accept (levelLo C) (levelHi C) j = true)
    {z r : ℝ} (hz : z ∈ Icc (C.low:ℝ) C.high) (h0 : 0 ≤ z) (hr : |r| ≤ 1) :
    0 ≤ s.total C (((a:ℝ)+b)/2) ((a:ℝ)*b) (real j) z r := by
  rw [← Sample.form_eq]
  exact (Entry.adjust_ok h _ _ _ _).nonneg p (level_range hz) h0 hr

theorem passed_ok {C : Context} {a b : ℚ} {V : Arc (Sample Interval)}
    (p : passed C a b V = true) {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (v : Sample.Fits V t (Sample.atX C x))
    {z r : ℝ} (hz : z ∈ Icc (C.low:ℝ) C.high) (h0 : 0 ≤ z) (hr : |r| ≤ 1)
    (hg : gram x z r ≤ 0) :
    (C.target:ℝ) ≤ C.polar a b x z r := by
  obtain ⟨j,hj,ha,hb,hc⟩ := Entry.proved p
  obtain ⟨u,w,y,hu,hw,hy,e⟩ := v
  have m : 0 ≤ (Sample.atX C x).total C (((a:ℝ)+b)/2) ((a:ℝ)*b) (real j) z r := by
    rw [e,Sample.total_join]
    exact bez_nonneg ht (entry_ok hu ha hz h0 hr) (entry_ok hw hb hz h0 hr)
      (entry_ok hy hc hz h0 hr)
  rw [Sample.total_eq] at m
  have l := mul_nonpos_of_nonneg_of_nonpos (real_zero.ge.trans (real_le hj)) hg
  linarith only [m,l]

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
