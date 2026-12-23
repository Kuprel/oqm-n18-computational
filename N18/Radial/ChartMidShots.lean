import N18.Radial.ChartMidRising

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc Real Mesh

namespace Edges

def drift (u v : ℤ) := Fixed.up ((v-u+26)^2) (8*unit)

theorem drift_ok {u v : ℤ} {a b : ℝ} (hu : Near u a 13) (hv : Near v b 13)
    (h : a ≤ b) : (b-a)^2/8 ≤ real (drift u v) := by
  have q : b-a ≤ real (v-u+26) := by
    rw [real_add,real_sub,show real 26 = 26*tick by simp [real,tick,div_eq_mul_inv]]
    rw [Near,abs_le] at hu hv
    linarith only [hu.2,hv.1]
  have t := pow_le_pow_left₀ (sub_nonneg.mpr h) q 2
  apply le_trans (div_le_div_of_nonneg_right t (by norm_num : (0:ℝ) ≤ 8))
  have e := Fixed.le_up ((v-u+26)^2) (show (0:ℤ) < 8*unit by decide)
  rw [Int.cast_pow,Int.cast_mul (8:ℤ),Int.cast_ofNat] at e
  unfold real drift
  have z := unit_cast
  field_simp
  linarith only [e]

def shot (A : MidCalc.Axis) (u v : ℤ) : Span :=
  let t := circular u
  let f := A.project t.sin (product t.cos (circular v).cos)
  (Span.pt f).pad 64

def points (E : Edges) (A : MidCalc.Axis) :=
  ((shot A E.a E.c).join (shot A E.a E.d)).join
    ((shot A E.b E.c).join (shot A E.b E.d))

def projected (E : Edges) (A : MidCalc.Axis) :=
  (E.points A).pad (drift E.a E.b + drift E.c E.d)

theorem shot_ok {w : Site} (hw : w.Valid) (k : Bool) {u v : ℤ} {x y : ℝ}
    (hu : Near u x 13) (hv : Near v y 13)
    (hx : x ∈ Icc 0 π) (hy : y ∈ Icc 0 π) :
    (shot (w.axisWords k) u v).Holds (coord w.c w.t k x y) := by
  have a := circular_ok hu hx (by norm_num)
  have b := circular_ok hv hy (by norm_num)
  have h := Site.project_near hw k (a.2.mono (by norm_num)) (a.1.mono (by norm_num))
    (b.1.mono (by norm_num)) (clamp_ok _)
  apply Span.near
  simpa only [Int.cast_ofNat] using h

end Edges

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
