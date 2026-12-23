import N18.Radial.ChartLatitudeScaleNorth
import N18.Radial.ChartLatitudeScalePartner
import N18.Radial.ChartLatitudeScaleLayer

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Vary
open Pole N18.Radial.TinyNative.Delta


open N18.Radial.TinyNative.Delta.Vary

def shift (T : Tilt) (m : ℚ) (g : Base) (B : Panel) (l u : ℚ) :=
  T.c * N18.Radial.TinyNative.Delta.Vary.length m g (directions B) l u

theorem shift_nn (T : Tilt) (m : ℚ) (g : Base) (B : Panel) (l u : ℚ) :
    0 ≤ shift T m g B l u := by
  apply mul_nonneg T.bias.1
  apply Rat.cast_nonneg.mpr
  rw [N18.Radial.TinyNative.Delta.Vary.length]
  split
  · exact le_rfl
  exact le_max_left ..

variable {Q : Scenario} {g : Base} {r : TinyNative.Delta.Rates} {B : Panel} {l u m : ℚ} {p : Values}

theorem kept_good (h : Setup g Q.T) (k : Prepared r Q) (hb : B.good)
    (hp : Grounded p) (ha : Alone p) (h₀ : 0 ≤ l) (hl : l < u)
    (hm : 0 < m) (hc : Q.T.c ≤ m) (ho : enough Native.table r g p (directions B) l u = true)
    (hv : Ordered (kept m Native.table r g p (directions B) l u)) :
    (translated Q.T B l u (shift Q.T m g B l u)).Good (Q.residual (vector p))
      (kept m Native.table r g p (directions B) l u) := by
  have hd : 0 < (u:ℝ)-l := sub_pos.mpr (Rat.cast_lt.mpr hl)
  have hs := shift_nn Q.T m g B l u
  rw [kept] at hv ⊢
  by_cases hn : (directions B).north = true
  · simp only [if_pos hn] at hv ⊢
    refine translated_good h hb hl hs hv.1 hv.2 ?_
    intro x hx
    refine le_trans (le_of_eq ?_) (north_scaled h k hb hn hp h₀ ho (translated_sub hl hs hx))
    simp only [translated,shift,N18.Radial.TinyNative.Delta.Vary.length,if_pos hn,
      Rat.cast_zero,mul_zero,add_zero,line,positionAt,meters,Rat.cast_mul]
    rw [show B.ring.y Q.T x.1.1 = (B.strip Q.T).y x.1.1 by rfl]
    field_simp
    ring
  simp only [if_neg hn] at hv ⊢
  refine translated_good h hb hl hs hv.1 hv.2 ?_
  intro x hx
  refine le_trans (le_of_eq ?_) (partner_scaled h k hb hn ha h₀ hm hc ho (translated_sub hl hs hx))
  simp only [translated,shift,N18.Radial.TinyNative.Delta.Vary.length,if_neg hn,line,
    Rat.cast_mul,Rat.cast_add,Rat.cast_sub]
  rw [show B.ring.y Q.T x.1.1 = (B.strip Q.T).y x.1.1 by rfl]
  field_simp
  ring

end Arch.Vary

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
