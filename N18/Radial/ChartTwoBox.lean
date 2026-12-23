import N18.Radial.ChartTwoPair

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


def extract (p : SeriesData) := (evaluate full p).quo guardBits

theorem Represents.extract_ok {p : SeriesData} {t y : ℝ} (h : Represents p t y)
    (ht : t ∈ Icc (0:ℝ) 1) : (extract p).Holds y := by
  have a : 0 < guardBits := by decide
  have b : (guardBits:ℝ) ≠ 0 := by exact_mod_cast a.ne'
  have c := (evaluate_ok (full_ok ht) h).quo a
  rwa [mul_div_cancel_left₀ _ b] at c

def Sample.box (V : Sample SeriesData) := V.map extract

theorem Sample.Encodes.box_ok {V : Sample SeriesData} {t : ℝ} {s : Sample ℝ}
    (h : V.Encodes t s) (ht : t ∈ Icc (0:ℝ) 1) : V.box.Holds s :=
  ⟨h.x.extract_ok ht,h.xx.extract_ok ht,h.p.extract_ok ht,h.z.extract_ok ht,
    h.u.extract_ok ht,h.q.extract_ok ht,h.y.extract_ok ht,h.v.extract_ok ht⟩

def eitherSign : Interval := ⟨-unit,unit⟩

theorem eitherSign_ok {r : ℝ} (h : |r| ≤ 1) : eitherSign.Holds r := by
  simpa only [Holds,eitherSign,real,Int.cast_neg,neg_div,div_self unit_cast.ne',mem_Icc] using abs_le.mp h

def below (A B : Interval) := decide (A.b ≤ B.a)

theorem below_ok {A B : Interval} {a b : ℝ} (h : below A B = true)
    (u : A.Holds a) (v : B.Holds b) : a ≤ b :=
  u.2.trans ((real_le (of_decide_eq_true h)).trans v.1)

theorem response_eq (p : Ball.Data) (s b : Bool) (x z r : ℝ) :
    response p s b x z r =
      sign b*Power.val x (Three.ofData p s).base +
      z*(sign b*Power.val x (Three.ofData p s).lat) +
      r*(sign b*Power.val x (Three.ofData p s).axis) := by
  rw [response,Three.eval]
  ring

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
