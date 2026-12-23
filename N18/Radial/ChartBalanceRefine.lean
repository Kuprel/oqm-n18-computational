import N18.Radial.ChartBalanceSeed

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


def refineSeries (b : Bool) (n : ℕ) (p : SeriesData) :=
  truncate n (rebase b p)

theorem Represents.refine {p : SeriesData} {t y : ℝ} (h : Represents p t y)
    (b : Bool) (n : ℕ) (ht : zoom b t ∈ Icc (0:ℝ) 1) :
    Represents (refineSeries b n p) (zoom b t) y := by
  apply truncate_ok n ht
  apply rebase_ok
  rw [zoom_ok]
  exact h

def Sample.refine (V : Sample SeriesData) (b : Bool) (n : ℕ) :=
  V.map (refineSeries b n)

theorem Sample.Encodes.refine {V : Sample SeriesData} {t : ℝ} {s : Sample ℝ}
    (h : V.Encodes t s) (b : Bool) (n : ℕ) (ht : zoom b t ∈ Icc (0:ℝ) 1) :
    (V.refine b n).Encodes (zoom b t) s :=
  ⟨h.x.refine b n ht,h.xx.refine b n ht,h.p.refine b n ht,h.z.refine b n ht,
    h.u.refine b n ht,h.q.refine b n ht,h.y.refine b n ht,h.v.refine b n ht⟩

theorem choose_zoom {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    ∃ b, zoom b t ∈ Icc (0:ℝ) 1 := by
  rcases le_total t (1/2) with e|e
  · exact ⟨false,show 2*t ∈ Icc (0:ℝ) 1 from
      ⟨by linarith only [h.1],by linarith only [e]⟩⟩
  · exact ⟨true,show 2*t-1 ∈ Icc (0:ℝ) 1 from
      ⟨by linarith only [e],by linarith only [h.2]⟩⟩

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
