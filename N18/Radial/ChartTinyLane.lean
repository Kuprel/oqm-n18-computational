import N18.Radial.ChartTinyFaces
import N18.Radial.ChartTinyRemoval

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur Finset Bank N18.Interpolation.LabelLaw.Ball.Offers


/-- Data on an angular interval. The lower end of the retained radial
interval is c*l. The residual demand has the net lower bound with
height between c*d and c*u. -/
structure Lane where
  S : Strip
  s : Bool
  b : Bool
  h : Axis → ℝ
  a : ℝ
  R : ℝ
  l : ℝ
  d : ℝ
  u : ℝ
  hh : ∀ i, 0 ≤ h i
  ha : 0 < a
  hR : 0 ≤ R
  gap : R < 2*a
  hl : 0 ≤ l
  hd : 0 ≤ d
  hu : d ≤ u

namespace Lane
variable (B : Lane)

def price (v : Axis → ℝ) := ∑ i, B.h i*v i
def vector (z : ℝ) (i : Axis) := B.h i*(B.S.weight*z)
def margin := 2*B.a-B.R
def force (v : Axis → ℝ) := (B.price v + max 0 (B.R-B.a)*B.u)/B.a

def limit (P : ℝ) :=
  if P < B.margin*B.d then 0 else
  if B.R ≤ B.a then max 0 ((P+B.R*B.d)/B.a-B.d)
  else max 0 ((P+(B.R-B.a)*min B.u (P/B.margin))/B.a)

def width (v : Axis → ℝ) := B.limit (B.price v)

def sites (f : Table → ℝ) (c : ℝ) :=
  {x | ∃ Y : Frame, x = tag B.s B.b Y ∧
    B.S.angle Y ∈ Icc B.S.α B.S.β ∧ c*B.l ≤ B.S.y Y ∧
    (∀ i, mark i x ≤ B.h i) ∧
    ∃ t ∈ Icc B.d B.u, net B.a B.R (c*t) (B.S.y Y-c*B.l) ≤ f x}

def capped (D : Set Table) (c W : ℝ) :=
  ∀ x ∈ D, B.S.y x.1.1 - c*B.l ≤ W

theorem margin_pos : 0 < B.margin := sub_pos.mpr B.gap

theorem price_nn {v : Axis → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ B.price v :=
  sum_nonneg fun i _ => mul_nonneg (B.hh i) (hv i)

theorem force_nn {v : Axis → ℝ} (hv : ∀ i, 0 ≤ v i) : 0 ≤ B.force v :=
  div_nonneg (add_nonneg (B.price_nn hv)
    (mul_nonneg (le_max_left _ _) (B.hd.trans B.hu))) B.ha.le

theorem width_nn (v : Axis → ℝ) : 0 ≤ B.width v := by
  unfold width limit
  split
  · exact le_rfl
  split <;> exact le_max_left _ _

theorem net_nn {f : Table → ℝ} {c : ℝ} (hc : 0 ≤ c) {x : Table} (hx : x ∈ B.sites f c) :
    0 ≤ f x := by
  obtain ⟨Y,_,_,_,_,t,ht,g⟩ := hx
  exact (mul_nonneg B.margin_pos.le (mul_nonneg hc (B.hd.trans ht.1))).trans
    ((net_flat B.ha.le _ _ _).trans g)

theorem force_le {c t z y : ℝ} {v : Axis → ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ t) (hz : z ∈ Icc B.d B.u)
    (h : net B.a B.R (c*z) y ≤ t*B.price v) : y ≤ t*B.force v := by
  have hr := (net_ramp B.ha.le B.R _ _).trans h
  have hu := mul_le_mul hc' hz.2 (B.hd.trans hz.1) (hc.trans hc')
  have e := mul_le_mul (le_max_right 0 (B.R-B.a)) hu
    (mul_nonneg hc (B.hd.trans hz.1)) (le_max_left _ _)
  rw [force,← mul_div_assoc,le_div_iff₀ B.ha]
  linarith only [e,hr]

theorem width_le {c z y : ℝ} {v : Axis → ℝ}
    (hc : 0 < c) (hz : z ∈ Icc B.d B.u)
    (h : net B.a B.R (c*z) y ≤ c*B.price v) : y ≤ c*B.width v := by
  have g : net B.a B.R z (y/c) ≤ B.price v := by
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [net,mul_add,mul_left_comm c B.a,mul_max_of_nonneg _ _ hc.le,mul_zero,
      mul_sub,mul_div_cancel₀ _ hc.ne']
    unfold net at h
    linarith only [h]
  have cap := north_cap B.ha B.gap hz.1 hz.2 g
  rw [mul_comm,← div_le_iff₀ hc]
  unfold width limit margin
  rw [if_neg (not_lt.mpr cap.1)]
  split
  · exact (cap.2.1 (by assumption)).trans (le_max_right _ _)
  · exact (cap.2.2 (le_of_not_ge (by assumption))).trans (le_max_right _ _)

end Lane

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
