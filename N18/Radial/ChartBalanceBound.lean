import N18.Radial.ChartBalanceSample

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


namespace Sample
open Fixed.Interval
open Fixed.Series (coefficient coefficient_ok)

structure Holds (A : Sample Interval) (s : Sample ℝ) : Prop where
  x : A.x.Holds s.x
  xx : A.xx.Holds s.xx
  p : A.p.Holds s.p
  z : A.z.Holds s.z
  u : A.u.Holds s.u
  q : A.q.Holds s.q
  y : A.y.Holds s.y
  v : A.v.Holds s.v

variable (C : Context) (m n : ℚ) (A : Sample Interval)

def bound (w : Interval) : Form Interval :=
  let a := (coefficient C.left.base).sub A.p
  let b := (coefficient C.left.slope).sub A.z
  let c := coefficient C.right.base
  let f := coefficient C.right.slope
  let l := coefficient (1-m)
  let k := coefficient (m-C.d^2*n)
  let g := coefficient (C.d*(m-n))
  let j := coefficient (C.d*n)
  let t := coefficient m
  ⟨((((l.mul a).add (t.mul c)).sub (k.mul A.q)).sub (coefficient C.target)).add
      (w.mul (A.xx.sub one)),
    ((l.mul b).add (t.mul f)).sub (k.mul A.y),
    ((((l.mul A.u).add (k.mul A.v)).opp).sub (g.mul (a.add A.q))).sub (j.mul c),
    ((g.mul (b.add A.y)).add (j.mul f)).opp.sub (((block 2).mul w).mul A.x),
    (g.mul (A.u.sub A.v)).add w,w⟩

theorem Holds.bound {A : Sample Interval} {s : Sample ℝ} (h : A.Holds s)
    {W : Interval} {w : ℝ} (hw : W.Holds w) :
    (A.bound C m n W).Holds (s.form C m n w) := by
  have a := (coefficient_ok C.left.base).sub h.p
  have b := (coefficient_ok C.left.slope).sub h.z
  have c := coefficient_ok C.right.base
  have f := coefficient_ok C.right.slope
  have l := coefficient_ok (1-m)
  have k := coefficient_ok (m-C.d^2*n)
  have g := coefficient_ok (C.d*(m-n))
  have j := coefficient_ok (C.d*n)
  have t := coefficient_ok m
  have v := block_ok 2
  rw [Int.cast_ofNat] at v
  rw [Rat.cast_sub,Rat.cast_one] at l
  rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_pow] at k
  rw [Rat.cast_mul,Rat.cast_sub] at g
  rw [Rat.cast_mul] at j
  exact ⟨((((l.mul a).add (t.mul c)).sub (k.mul h.q)).sub (coefficient_ok C.target)).add
      (hw.mul (h.xx.sub one_ok)),
    ((l.mul b).add (t.mul f)).sub (k.mul h.y),
    ((((l.mul h.u).add (k.mul h.v)).opp).sub (g.mul (a.add h.q))).sub (j.mul c),
    ((g.mul (b.add h.y)).add (j.mul f)).opp.sub ((v.mul hw).mul h.x),
    (g.mul (h.u.sub h.v)).add hw,hw⟩

end Sample
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
