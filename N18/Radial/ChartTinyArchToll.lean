import N18.Radial.ChartTinyArchQuote

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Fixed Fixed.Interval

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u : ℚ} {R : Frame}

theorem sign_pos_eq {e a : Bool} (h : sign a = sign e) : e = a := by
  cases a <;> cases e <;> norm_num [sign] at h <;> rfl

theorem sign_neg_eq {e a : Bool} (h : sign a * -1 = sign e) : (!e) = a := by
  cases a <;> cases e <;> norm_num [sign] at h <;> rfl

theorem toll_ok (h : Setup g Q.T) (k : Prepared r Q) (hR : Interior R)
    (hv : (view g B l u).Holds Q.T R) {a e : Bool} (he : Q.T.eps R a = sign e) :
    (toll r g (directions B) l u e:ℝ) ≤ max 0 (Q.T.rate B.ring.C R a Q.P Q.step) := by
  let y := positionAt g B l u
  let ask := TinyNative.Delta.quoteAt r g (directions B) ((directions B).shift l u) y.z e
  change ((max 0 (if 0 < y.e.a then ask e else if y.e.b < 0 then ask (!e)
    else min (ask e) (ask (!e))):ℚ):ℝ) ≤ _
  rw [Rat.cast_max,Rat.cast_zero]
  apply max_le_max le_rfl
  have ht : y.e.interval.Holds (Q.T.e R) := (projected h B l u).e.symm ▸ hv.E
  have hp := quote_ok h k hR hv he
  rcases sq_eq_one_iff.mp (Q.T.e_sq R) with v|v
  · have ha : e = a := by
      rw [Tilt.eps,v,mul_one] at he
      exact sign_pos_eq he
    have hf : ¬ y.e.b < 0 := by
      intro hm
      have hx : real y.e.interval.b < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hm) unit_cast
      linarith only [v,ht.2,hx]
    suffices (if 0 < y.e.a then ask e else if y.e.b < 0 then ask (!e)
        else min (ask e) (ask (!e))) ≤ ask a from (Rat.cast_le.mpr this).trans hp
    rw [if_neg hf,← ha]
    split
    · exact le_rfl
    exact min_le_left _ _
  have ha : (!e) = a := by
    rw [Tilt.eps,v] at he
    exact sign_neg_eq he
  have hf : ¬ 0 < y.e.a := by
    intro hm
    have hx : 0 < real y.e.interval.a := div_pos (by exact_mod_cast hm) unit_cast
    linarith only [v,ht.1,hx]
  suffices (if 0 < y.e.a then ask e else if y.e.b < 0 then ask (!e)
      else min (ask e) (ask (!e))) ≤ ask a from (Rat.cast_le.mpr this).trans hp
  rw [if_neg hf,← ha]
  split
  · exact le_rfl
  exact min_le_right _ _

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
