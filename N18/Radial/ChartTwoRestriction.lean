import N18.Radial.ChartTwoNarrow

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


namespace Context

def restricted (C : Context) := decide (0 ≤ C.d ∧ C.d ≤ 7/100 ∧ 0 ≤ C.low ∧ C.high ≤ 1)

theorem limits {C : Context} (e : C.restricted = true) {z : ℝ}
    (hz : z ∈ Icc (C.low:ℝ) C.high) :
    (C.d:ℝ) ∈ Icc (0:ℝ) (7/100) ∧ z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true e
  exact ⟨⟨by exact_mod_cast a,by simpa only [Rat.cast_div,Rat.cast_ofNat] using (show (C.d:ℝ) ≤ ((7/100:ℚ):ℝ) from Rat.cast_le.mpr b)⟩,
    (show 0 ≤ (C.low:ℝ) by exact_mod_cast c).trans hz.1,
    hz.2.trans (by exact_mod_cast d)⟩

theorem pairing {C : Context} (e : C.restricted = true) {k z t x r y : ℝ}
    (hk : k ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (C.low:ℝ) C.high)
    (hx : Project (C.d*k) z t x r) (ho : y ≤ x)
    (hw : x*(1+C.d*k*t)+y*(1-C.d*k*t) = 2*(C.d*k)*z) :
    Pairing (C.d*k) z t x y := by
  obtain ⟨a,b⟩ := limits e hz
  exact ⟨⟨mul_nonneg a.1 hk.1,(mul_le_of_le_one_right a.1 hk.2).trans a.2⟩,
    b,hx.tilt,ho,hw⟩

theorem tight_ask {C : Context} {k z t x r : ℝ} (e : C.restricted = true)
    (hk : k ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (C.low:ℝ) C.high)
    (h : Project (C.d*k) z t x r) (a : Tight C x z r) :
    C.ask k z t x r ≤ (1-k)*(ordinaryLimit:ℝ)+k*(1+C.d*t)*ordinaryLimit := by
  have d := (limits e hz).1
  have u : 0 ≤ 1+(C.d:ℝ)*t := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h.tilt).1 d.1,d.2]
  exact add_le_add (mul_le_mul_of_nonneg_left a.1 (sub_nonneg.mpr hk.2))
    (mul_le_mul_of_nonneg_left a.2 (mul_nonneg hk.1 u))

def ordinaryTest (C : Context) :=
  let budget := 2*ordinaryLimit+C.margin
  if C.b then C.left.check C.low C.high budget && C.right.check C.low C.high budget &&
    quarter C else true

end Context
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
