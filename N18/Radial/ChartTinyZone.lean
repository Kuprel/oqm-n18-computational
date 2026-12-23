import N18.Radial.ChartTinyClaim
import N18.Radial.ChartTinySlopes

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole

def targeted (S : Source) (step : ℚ) (s b a : Bool) (z : ℝ) :=
  sign b * ((1+sign a*(step:ℝ)) * Circle.response s S.data (sign a*z) z (sign a))

structure Endpoint (S : Source) (step : ℚ) (d : Table → ℝ) : Prop where
  nn : ∀ x, 0 ≤ d x
  lower : ∀ R, Interior R → ∀ s b a, targeted S step s b a (Hats.height R) ≤ d (tag s b R)

def polarity (C : Circle) : ℚ := if C = .half then -1 else 1
def bitSign (a : Bool) : ℚ := if a then 1 else -1

theorem bitSign_eq (a : Bool) : (bitSign a:ℝ) = sign a := by
  cases a <;> simp [bitSign,sign]

theorem polarity_eq (C : Circle) : (polarity C:ℝ) = C.polarity := by
  cases C <;> simp [polarity,Circle.polarity]

structure Zone where
  C : Circle
  b : Bool
  l : ℚ
  u : ℚ
  deriving DecidableEq

namespace Zone
variable (Z : Zone)

def choice := if 0 ≤ bitSign Z.b * polarity Z.C * (Z.l+Z.u-2*Z.C.root) then true else false
def radius (z : ℚ) :=
  bitSign Z.b * bitSign Z.choice * polarity Z.C * (z-Z.C.root)

def valid := decide (Z.l < Z.u ∧ 0 ≤ Z.radius Z.l ∧ 0 ≤ Z.radius Z.u) &&
  aligned Z.C.straight Z.b Z.l Z.u

theorem factorized (S : Source) (step : ℚ) (t : ℝ) :
    let z := line Z.l Z.u t
    let η := sign Z.choice
    targeted S step Z.C.straight Z.b Z.choice z =
      line (Z.radius Z.l) (Z.radius Z.u) t *
        ((1+η*step) * Z.C.slope S.data z z η η) := by
  dsimp only
  rw [targeted,Z.C.factorization S.signs S.parity _ _ _ (sign_sq _)]
  simp only [radius,Rat.cast_mul,Rat.cast_sub,bitSign_eq,polarity_eq]
  unfold line
  ring

open Fixed Fixed.Interval

def span := (Fixed.Series.coefficient Z.l).hull (Fixed.Series.coefficient Z.u)

def floor (step : ℚ) (P : Slopes) : ℚ :=
  let E := Fixed.Series.coefficient (bitSign Z.choice)
  let v := (Fixed.Series.coefficient (1+bitSign Z.choice*step)).mul
    (P.read Z.C Z.span Z.span E E)
  max 0 ((v.a:ℚ)/Fixed.unit)

theorem span_ok {t : ℝ} (ht : t ∈ Icc 0 1) :
    Z.span.Holds (line Z.l Z.u t) := by
  have hl : Z.span.Holds Z.l := (Fixed.Series.coefficient_ok Z.l).hull_left _
  have hu : Z.span.Holds Z.u := (Fixed.Series.coefficient_ok Z.u).hull_right _
  refine ⟨?_,line_bound ht hl.2 hu.2⟩
  exact le_trans (le_of_eq (show real Z.span.a = line (real Z.span.a) (real Z.span.a) t
    by unfold line; ring)) (line_le ht hl.1 hu.1)

theorem floor_ok (S : Source) (step : ℚ) {t : ℝ} (ht : t ∈ Icc 0 1)
    {z : ℝ} (he : z = line Z.l Z.u t) (hz : |z| ≤ 1) :
    let η := sign Z.choice
    (Z.floor step (Slopes.pack Z.C S.data):ℝ) ≤
      max 0 ((1+η*step) * Z.C.slope S.data z z η η) := by
  have hs : Z.span.Holds z := he.symm ▸ Z.span_ok ht
  have hf := Fixed.Series.coefficient_ok (bitSign Z.choice)
  have hc := Fixed.Series.coefficient_ok (1+bitSign Z.choice*step)
  rw [bitSign_eq] at hf
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_one,bitSign_eq] at hc
  have r := hc.mul (Slopes.read_ok Z.C S.data hs hs hf hf hz (sign_sq _))
  rw [floor,Rat.cast_max,Rat.cast_zero,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  exact max_le_max le_rfl r.1

end Zone
end Pole

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
