import N18.Radial.ChartTinyArchChord

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


open Fixed Fixed.Interval

def periodic (r : Factor) (j : Fin 3) :=
  if r.use then signal (real r.lo) (real r.hi) j else fun _ => (1:ℝ)/2

def bounds (r : Factor) := real r.lo ≤ 1 ∧ 0 ≤ real r.hi

theorem bounds_ok (f z : Fast.Word) : bounds (ratios f z) := by
  unfold bounds ratios
  simp only [real_min,real_max,real_zero]
  have hu : real Fast.Word.unit = 1 := div_self unit_cast.ne'
  exact ⟨(min_le_left _ _).trans_eq hu,le_max_left ..⟩

theorem periodic_cont (r : Factor) (j : Fin 3) : Continuous (periodic r j) := by
  unfold periodic
  split
  · exact signal_cont _ _ _
  exact continuous_const

theorem periodic_nn {r : Factor} (h : bounds r) (j : Fin 3) (y : ℝ) : 0 ≤ periodic r j y := by
  unfold periodic
  split
  · exact signal_nn h.1 h.2 j y
  norm_num

theorem periodic_le {r : Factor} {x y : ℝ} (j : Fin 3) (hx : x ∈ Icc (0:ℝ) 1)
    (h : r.use = true → real r.lo * sine2 y ≤ 1-x ∧ 1-x ≤ real r.hi * sine2 y) :
    Cap.shape j x ≤ periodic r j y := by
  unfold periodic
  split
  · next g =>
    have hh := h g
    have e : x ≤ 1-real r.lo*sine2 y := by linarith only [hh.1]
    have a := sub_nonneg.mpr hx.2
    fin_cases j
    · simp only [Cap.shape,signal,wave]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ a hh.2 _) (by norm_num)
    · simpa [Cap.shape,signal,wave,mul_comm x] using
        (mul_le_mul hh.2 e hx.1 (a.trans hh.2))
    · simpa [Cap.shape,signal,wave] using
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 e 2) (by norm_num : (0:ℝ) ≤ 2)
  exact Cap.shape_le j hx

theorem holds_positive {X : Interval} {x : ℝ} (h : X.Holds x) (e : 0 < X.a) :
    X.positive.Holds (x⁻¹) := by
  rw [show X.positive = X.inv by
    unfold Interval.positive
    rw [max_eq_right (show 1 ≤ X.a by omega)]]
  exact h.inv e

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
