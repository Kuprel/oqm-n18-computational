import N18.Radial.ChartMidPairError
import N18.Radial.ChartMidSampleGram

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Rule
open MidCalc

variable {n : ℕ} {J : Rule n} {k : ℝ}

def masses (J : Rule n) (i : Fin n) := Fixed.Circle.round (J.weight i / 2)

def point (J : Rule n) (m r : ℝ) (i : Fin n) (s : Bool) :=
  if s then m + r*J.node i else m - r*J.node i

theorem paired_near (hJ : J.Valid) (hn : n ≤ 7) {m r : ℝ}
    {f : ℝ → ℝ} {z : Fin n → Bool → ℤ}
    (hb : ∀ x, |f x| ≤ 2500) (hk : k ≤ 20000000)
    (h : ∀ i s, Near (z i s) (f (J.point m r i s)) k) :
    Near (paired J.masses z) (J.approx f m r) (36000 + k) := by
  have q (i : Fin n) := half_near (hJ.2.1 i) (hb _) (hb _) (h i true) (h i false) hk
  have t := sumI_near q
  have hw : (∑ i, (J.weight i : ℝ)) = 1 := by exact_mod_cast hJ.2.2
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hw,one_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at t
  have he : (n:ℝ) ≤ 7 := by exact_mod_cast hn
  exact t.mono (by linarith only [he])

theorem tensor_near (hJ : J.Valid) (hn : n ≤ 7) {m r w t : ℝ}
    {f : ℝ → ℝ → ℝ} {z : Fin n → Bool → Fin n → Bool → ℤ}
    (hb : ∀ x y, |f x y| ≤ 2500)
    (h : ∀ i s j b, Near (z i s j b)
      (f (J.point m r i s) (J.point w t j b)) 15000000) :
    Near (doubleMean J.masses z) (J.grid f m w r t) 15100000 := by
  have e (i s) := paired_near hJ hn (hb _) (by norm_num) (h i s)
  exact (paired_near (m:=m) (r:=r) (f:=fun x => J.approx (f x) w t)
    hJ hn (fun x => approx_bound hJ (hb x) _ _) (by norm_num) e).mono (by norm_num)

end Rule

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
