import N18.Radial.ChartBalanceArc

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


def halfArg (b : Bool) (x : ℝ) := if b then -x else x

def beginSeries (b : Bool) (p : Power.P) :=
  encode guardBits (if b then Fixed.Series.reverse false p else p)

theorem begin_ok (b : Bool) (p : Power.P) (t : ℝ) :
    Represents (beginSeries b p) t (Power.val (halfArg b t) p) := by
  cases b
  · exact encode_ok guardBits p t
  · have a : Power.val t (Fixed.Series.reverse false p) = Power.val (-t) p :=
      Fixed.Series.reverse_ok false p t
    rw [show halfArg true t = -t by rfl,← a]
    exact encode_ok _ _ _

def signedSeries (b v : Bool) (p : Power.P) :=
  beginSeries b (if v then p else Power.scale (-1) p)

theorem signed_ok (b v : Bool) (p : Power.P) (t : ℝ) :
    Represents (signedSeries b v p) t (sign v*Power.val (halfArg b t) p) := by
  cases v
  · have k := begin_ok b (Power.scale (-1) p) t
    rw [Power.val_scale,Rat.cast_neg,Rat.cast_one] at k
    exact k
  · simp only [sign,if_true,one_mul,signedSeries]
    exact begin_ok _ _ _

def seed (C : Context) (b : Bool) : Sample SeriesData :=
  let p := Three.ofData C.p C.s
  let q := Three.ofData C.q C.s
  let f := signedSeries b C.b
  ⟨beginSeries b [0,1],beginSeries b [0,0,1],
    f p.base,f p.lat,f p.axis,f q.base,f q.lat,f q.axis⟩

theorem seed_ok (C : Context) (b : Bool) (t : ℝ) :
    (seed C b).Encodes t (Sample.atX C (halfArg b t)) := by
  have x := begin_ok b [0,1] t
  have y := begin_ok b [0,0,1] t
  rw [Power.id_val] at x
  rw [Power.val,Power.id_val,Rat.cast_zero,zero_add,← pow_two] at y
  exact ⟨x,y,signed_ok _ _ _ _,signed_ok _ _ _ _,signed_ok _ _ _ _,
    signed_ok _ _ _ _,signed_ok _ _ _ _,signed_ok _ _ _ _⟩

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
