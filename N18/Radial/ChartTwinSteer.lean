import N18.Radial.ChartTwoOrdinary

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


namespace Twin

def rootBand (X : Interval) :=
  let Y := X.mul X
  (X.mul (Y.sub (coefficient ((1/2:ℚ)^2)))).mul (Y.sub (coefficient ((37/40:ℚ)^2)))

theorem rootBand_ok {X : Interval} {x : ℝ} (h : X.Holds x) :
    (rootBand X).Holds (roots x) := by
  have p := coefficient_ok ((1/2:ℚ)^2)
  have q := coefficient_ok ((37/40:ℚ)^2)
  simp only [Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at p q
  have a := h.mul h
  rw [← pow_two] at a
  exact (h.mul (a.sub p)).mul (a.sub q)

def deny (b : Bool) (X : Interval) := below ((rootBand X).flip b) Interval.zero

theorem can_feed {C : Context} (s : C.s = false)
    {X : Interval} {x : ℝ} (h : X.Holds x) (p : C.positive x) :
    deny C.b X = false := by
  simp only [Context.positive,factor,s,Bool.false_eq_true,if_false] at p
  by_contra! e
  have l : deny C.b X = true := by simpa using e
  exact p.not_ge (below_ok l ((rootBand_ok h).flip _) Interval.zero_ok)

def steer (Z X : Interval) : Interval :=
  let a := X.mul Z
  let w := ((one.sub (X.mul X)).mul (one.sub (Z.mul Z))).sqrt0
  (a.add ⟨-w.b,w.b⟩).intersect eitherSign

theorem steer_ok {Z X : Interval} {c z t x r : ℝ}
    (e : Project c z t x r) (hz : Z.Holds z) (hx : X.Holds x) :
    (steer Z X).Holds r := by
  have g := e.bound
  unfold gram at g
  have a : (r-x*z)^2 ≤ (1-x*x)*(1-z*z) := by linarith only [g]
  have b := ((one_ok.sub (hx.mul hx)).mul (one_ok.sub (hz.mul hz))).sqrt0
    ((sq_nonneg _).trans a)
  have w := (Real.abs_le_sqrt a).trans b.2
  have u : (Interval.mk (-(((one.sub (X.mul X)).mul (one.sub (Z.mul Z))).sqrt0.b))
      (((one.sub (X.mul X)).mul (one.sub (Z.mul Z))).sqrt0.b)).Holds (r-x*z) :=
    ⟨by rw [real_neg]; exact (abs_le.mp w).1,(abs_le.mp w).2⟩
  have v := (hx.mul hz).add u
  rw [add_sub_cancel] at v
  exact v.inter (eitherSign_ok e.axis)

end Twin
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
