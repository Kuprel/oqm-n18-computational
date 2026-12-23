import N18.Radial.ChartLatitudeScaleDrift
import N18.Radial.ChartLatitudeScaleLaws

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta


open N18.Radial.TinyNative.Delta.Vary

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u m : ℚ} {p : Values}

theorem partner_scaled (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hn : (directions B).north ≠ true) (hp : Alone p) (h₀ : 0 ≤ l)
    (hm : 0 < m) (hc : Q.T.c ≤ m) (ho : enough Native.table r g p (directions B) l u = true)
    {x : Table} (hx : x ∈ (panel Q.T B l u).cut 1) :
    let a := (ridge g (directions B) l u).slope
    let v := intercept g (directions B) l u
    let z := N18.Radial.TinyNative.Delta.Vary.residual m a v l
    (lead r g (directions B) l u:ℝ) * (z + a *
      (B.ring.y Q.T x.1.1 - l - Q.T.c*lossRate m a v l)) ≤ Q.residual (vector p) x := by
  have hz := B.sector.other _ hx.1.1 (fun e => hn ((north_iff B).mpr e))
  have hv := sight h hb hx.1.1
  have hy : 0 ≤ B.ring.y Q.T x.1.1 := (Rat.cast_nonneg.mpr h₀).trans hx.1.1.2.1.1
  have ha : (0:ℝ) ≤ lead r g (directions B) l u := Rat.cast_nonneg.mpr (toll_nn ..)
  have hb' : (0:ℝ) ≤ follow r g (directions B) l u := Rat.cast_nonneg.mpr (toll_nn ..)
  rw [enough,if_neg hn] at ho
  rw [Scenario.residual,Tiny.debit,bill_partner hp hz,mul_zero,sub_zero,
    congrArg Q.f (B.sector.tag_eq _ hx.1.1)]
  refine le_trans ?_ (full_price h k hx.1.2 hv hy)
  have ht := (intercept_bound (v:=intercept g (directions B) l u)
    (of_decide_eq_true ho) hm h₀ ⟨Q.T.bias.1,hc⟩ _).trans (ridge_scaled h hv hy)
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ht.trans (le_max_right _ _)) ha)
    (mul_nonneg hb' (le_max_left ..))

end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
