import N18.Radial.ChartTinyTrack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole

open Fixed Fixed.Interval

open Cap (envelope envelope_ok unit_abs)

structure Guide where
  low : ℚ
  high : ℚ
  discount : ℚ

def Guide.Valid (G : Guide) (Q : Scenario) :=
  Near Q.T ∧ (0:ℝ) ≤ G.discount ∧ (G.discount:ℝ) ≤ 1-Q.T.c ∧
    ∀ a, Q.T.mix a Q.step ∈ Icc (G.low:ℝ) G.high

namespace Cell
variable (J : Cell) (B : Ring)

def dir := bitSign (flag B)

def axialRange :=
  if 9/1000 ≤ J.base B then envelope (dir B-1/20000) (dir B+1/20000)
  else envelope (-1-1/20000) (1+1/20000)

def span (G : Guide) (P Q : Slopes) :=
  Slopes.merged P Q B.C (envelope (J.start B) (J.finish B))
    (envelope (J.low B) (J.high B)) (J.axialRange B)
    (Series.coefficient (dir B)) (envelope G.low G.high)

def amount (G : Guide) (P Q : Slopes) : ℚ :=
  max 0 (((J.span B G P Q).a:ℚ)/Fixed.unit)

theorem axial_ok {T : Tilt} (h : Near T) {R : Frame} (g : J.active B T R) {a : Bool}
    (he : T.eps R a = sign (flag B)) :
    (J.axialRange B).Holds (axial T.c T.t a) := by
  have u := abs_le.mp (h.axis_rate a)
  unfold axialRange
  split
  · next hr =>
    have e := T.eps_den R a
    rw [he,J.plus B h g hr,mul_one] at e
    apply envelope_ok
    simp only [dir,Rat.cast_sub,Rat.cast_add,bitSign_eq,e]
    push_cast
    constructor <;> linarith only [u.1,u.2]
  apply envelope_ok
  have e := abs_le.mp (unit_abs (sign_sq a)).le
  push_cast
  constructor <;> linarith only [e.1,e.2,u.1,u.2]

theorem span_ok {Q : Scenario} {G : Guide} (h : G.Valid Q)
    {R : Frame} (hR : Interior R) (g : J.active B Q.T R) {a : Bool}
    (he : Q.T.eps R a = sign (flag B)) :
    (J.span B G (Slopes.pack B.C Records.polar) (Slopes.pack B.C Q.P.data)).Holds
      (Q.T.rate B.C R a Q.P Q.step) := by
  have e : (Series.coefficient (dir B)).Holds (Q.T.eps R a) := by
    rw [he,← bitSign_eq]
    exact Series.coefficient_ok _
  have hf : 99/100 ≤ Q.T.t := by
    have ht : 999967/1000000 ≤ Q.T.t := h.1.1
    linarith only [ht]
  have hf' : (Source.first Q.T.t).data = Records.polar := by rw [Source.first,if_pos hf]; rfl
  rw [← hf']
  exact Slopes.merged_ok Q.T B.C hR a Q.P Q.step
    (envelope_ok (J.stars B h.1 g a)) (envelope_ok (J.heights B h.1 g).1)
    (J.axial_ok B h.1 g he) e (envelope_ok (h.2.2.2 a))

end Cell

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
