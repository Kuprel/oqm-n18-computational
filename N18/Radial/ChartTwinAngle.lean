import N18.Radial.ChartBalancePacked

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

def angle (B Z X : Interval) : Interval :=
  let R := steer Z X
  let D := one.sub (B.mul R)
  if 0 < D.a then ((R.sub B).divide D).intersect eitherSign else eitherSign

theorem angle_ok {B Z X : Interval} {c z t x r : ℝ}
    (e : Project c z t x r) (hc : B.Holds c) (hz : Z.Holds z) (hx : X.Holds x) :
    (angle B Z X).Holds t := by
  have p := steer_ok e hz hx
  have q := one_ok.sub (hc.mul p)
  have g := eitherSign_ok e.tilt
  simp only [angle]
  split
  · next h =>
    have a := (p.sub hc).divide q h
    have u : 0 < 1-c*r := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr h) unit_cast) q.1
    rw [show (r-c)/(1-c*r) = t from (div_eq_iff u.ne').mpr (by linarith only [e.rate])] at a
    exact a.inter g
  · exact g

def outside (A B : Interval) := decide (A.b < B.a ∨ B.b < A.a)

theorem outside_no {A B : Interval} {x : ℝ} (a : A.Holds x) (b : B.Holds x) :
    outside A B = false := by
  have u {m n : ℤ} (h : m < n) : real m < real n :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr h) unit_cast
  apply decide_eq_false
  rintro (e|e)
  · exact (u e).not_ge (b.1.trans a.2)
  · exact (u e).not_ge (a.1.trans b.2)

def miss (B Z T X Y : Interval) :=
  let w := B.mul T
  outside ((X.mul (one.add w)).add (Y.mul (one.sub w))) (times 2 (B.mul Z))

theorem miss_no {B Z T X Y : Interval} {c z t x y : ℝ}
    (e : Pairing c z t x y) (hc : B.Holds c) (hz : Z.Holds z)
    (ht : T.Holds t) (hx : X.Holds x) (hy : Y.Holds y) :
    miss B Z T X Y = false := by
  have p := (hx.mul (one_ok.add (hc.mul ht))).add (hy.mul (one_ok.sub (hc.mul ht)))
  have q := (hc.mul hz).times 2
  rw [e.total] at p
  rw [Int.cast_ofNat,← mul_assoc] at q
  exact outside_no p q

end Twin
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
