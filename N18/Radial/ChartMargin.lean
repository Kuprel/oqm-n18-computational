import N18.Radial.ChartRound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice
open Bank Fixed Fixed.Circle

def error (s b : Bool) (i : Fin 13) (X D : Interval) :=
  ((((X.rise D).mul D).mul D).divide (dist s b i)).quo 8

def margin (s b : Bool) (i : Fin 13) (x d : ℝ) :=
  min 1 (x+d) * d^2 / (8*(high s b i-low s b i))

theorem error_ok (s b : Bool) (i : Fin 13) {X D : Interval} {x d : ℝ}
    (hx : X.Holds x) (hd : D.Holds d) :
    margin s b i x d ≤ real (error s b i X D).b := by
  let w := min Fixed.unit (X.b+D.b)
  have g := ((((Interval.point_ok w).mul hd).mul hd).divide (dist_ok s b i)
    (dist_pos s b i)).quo (by decide : (0:ℤ)<8)
  rw [Int.cast_ofNat,mul_assoc,← sq,div_div,mul_comm _ (8:ℝ)] at g
  apply le_trans _ g.2
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Interval.rise_le hx hd) (sq_nonneg _))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (room _ _ _).le))

def leftSize (s b : Bool) (i : Fin 13) (X : Interval) :=
  Fixed.unit-(fraction s b i X).a

def rightSize (s b : Bool) (i : Fin 13) (X D : Interval) :=
  (fraction s b i X).b+(error s b i X D).b

variable (s b : Bool) (i : Fin 13) {x d : ℝ} {X D : Interval}
    (hx : x ∈ Icc (z i.val:ℝ) (z (i.val+1):ℝ)) (h : X.Holds x)

include hx h
theorem left_bound : max 0 (1-frac s b i x) ≤ real (leftSize s b i X) := by
  rw [max_eq_right (sub_nonneg.mpr (frac_range s b i hx).2),leftSize,real_sub,real_one]
  exact sub_le_sub le_rfl (fraction_ok s b i hx h).1

theorem right_bound (hd : D.Holds d) (hd' : 0 ≤ d) :
    max 0 (frac s b i x + margin s b i x d) ≤ real (rightSize s b i X D) := by
  have hn : 0 ≤ x := le_trans (Rat.cast_nonneg.mpr (breaks i).1) hx.1
  have m : 0 ≤ margin s b i x d := by
    have e := sub_pos.mpr (room s b i)
    unfold margin
    positivity
  rw [max_eq_right (add_nonneg (frac_range s b i hx).1 m),rightSize,real_add]
  exact add_le_add (fraction_ok s b i hx h).2 (error_ok s b i h hd)

end Chart.Lattice
end
end N18.Interpolation.LabelLaw.Ball
