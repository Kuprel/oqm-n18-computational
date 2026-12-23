import N18.Radial.ChartMidLocalWords

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Edges
variable (E : Edges)

def width := max (E.b-E.a) (E.d-E.c) + 26
def fits (n : ℤ) : Bool := decide (E.width * n ≤ unit)

variable {E}

theorem width_ok {P : Pane} (h : E.Matches P 13) :
    2*P.u ≤ real E.width ∧ 2*P.v ≤ real E.width := by
  have r : real 26 = 26*tick := by simp [real,tick,div_eq_mul_inv]
  have l := add_le_add (real_mono (le_max_left (E.b-E.a) (E.d-E.c))) (le_refl (real 26))
  have u := add_le_add (real_mono (le_max_right (E.b-E.a) (E.d-E.c))) (le_refl (real 26))
  obtain ⟨a,b,c,d⟩ := h
  rw [Near,abs_le] at a b c d
  rw [width,real_add,r]
  rw [real_sub,r] at l u
  unfold Pane.u Pane.v
  constructor
  · linarith only [l,b.1,a.2]
  · linarith only [u,d.1,c.2]

theorem fits_ok {P : Pane} {n : ℤ} (h : E.Matches P 13) (hn : 0 < n) (f : E.fits n) :
    P.u ≤ 1/(2*(n:ℝ)) ∧ P.v ≤ 1/(2*(n:ℝ)) := by
  have t := real_mono (of_decide_eq_true f)
  rw [mul_comm,real_mul,real_unit] at t
  have b : real E.width ≤ 1/(n:ℝ) :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).le.trans t)
  have e : 1/(2*(n:ℝ)) = 1/(n:ℝ)/2 := by ring
  rw [e]
  have a := width_ok h
  constructor <;> linarith only [a.1,a.2,b]

def formula (E : Edges) : Σ n, Rule n :=
  if E.fits 2048 then ⟨2,Rule.rule2⟩ else
  if E.fits 256 then ⟨3,Rule.rule3⟩ else
  if E.fits 64 then ⟨4,Rule.rule4⟩ else
  if E.fits 32 then ⟨5,Rule.rule5⟩ else ⟨7,Rule.rule7⟩

def appropriate (P : Pane) (J : Σ n, Rule n) := J.1 ≤ 7 ∧ J.2.Ready P.u P.v

theorem ready {P : Pane} (h : E.Matches P 13) (fine : E.fits 16) :
    E.formula.1 ≤ 7 ∧ E.formula.2.Ready P.u P.v := by
  change appropriate P E.formula
  unfold formula
  split
  · next f =>
    have u := fits_ok h (by decide) f
    norm_num at u
    exact ⟨by decide,Rule.ready2 u.1 u.2⟩
  split
  · next f =>
    have u := fits_ok h (by decide) f
    norm_num at u
    exact ⟨by decide,Rule.ready3 u.1 u.2⟩
  split
  · next f =>
    have u := fits_ok h (by decide) f
    norm_num at u
    exact ⟨by decide,Rule.ready4 u.1 u.2⟩
  split
  · next f =>
    have u := fits_ok h (by decide) f
    norm_num at u
    exact ⟨by decide,Rule.ready5 u.1 u.2⟩
  · have u := fits_ok h (by decide) fine
    norm_num at u
    exact ⟨by decide,Rule.ready7 u.1 u.2⟩

end Edges

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
