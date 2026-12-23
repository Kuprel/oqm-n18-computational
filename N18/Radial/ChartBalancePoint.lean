import N18.Radial.ChartBalanceContexts

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Bank Chart.Lattice
open N18.Interpolation.LabelLaw.Ball.Offers (Patch lowPairs)


theorem Covers.at_point {D : Zone} {q : Ball.Data} {d : ℚ} {ps : List Patch}
    (h : Covers (source D.u) q d ps) (hq : q.Signs) (hd : (d:ℝ) ∈ Ioc (0:ℝ) 1)
    (e : D.Good) (s b : Bool) (i : Fin 13) {y : Box.Point} (hy : y ∈ cube Box.Pair)
    (hc : D.c.val y ∈ Icc (0:ℝ) d)
    (hz : D.α.sin.val y ∈ Icc (Lattice.low s b i) (Lattice.high s b i)) :
    Fixed.real (floorWord (s,b)) ≤ (D.incidence d ps s b i).val y -
      Jet.demand (D.signed q d s b) y := by
  have hp : (source D.u).Signs := (source_ok _).choose
  have hk : D.c.val y/d ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hc.1 hd.1.le,(div_le_one hd.1).mpr hc.2⟩
  have x := projected D e hy hd.1.ne' true
  have w := projected D e hy hd.1.ne' false
  simp only [Zone.offset,sign,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul] at x w
  have eq := at_pair D e hy
  have l := (h s b i).bound hp hq ⟨hd.1.le,hd.2⟩ hk hz (sin_range D hy) x w
    (by
      change (D.X true).val y*(1+d*(D.c.val y/d)*D.t.val y) +
        (D.X false).val y*(1-d*(D.c.val y/d)*D.t.val y) = 2*(d*(D.c.val y/d))*D.α.sin.val y
      rw [mul_div_cancel₀ _ hd.1.ne']
      exact eq)
  apply (floorWord_ok s b).trans
  rw [income_val,Jet.demand,take_val D true _ hd.1.ne',take_val D false _ hd.1.ne']
  simp only [Zone.offset,sign,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul]
  exact l

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
