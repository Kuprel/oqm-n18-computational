import N18.Radial.ChartTinyArchGlowSignal

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Glow
open TinyNative.Delta.Glint Fixed Fixed.Interval

theorem sharp {x y : ℝ} {q : ℚ} {r : Factor} {j : Fin 3}
    (hx : x ∈ Icc (0:ℝ) 1) (hq : 0 < q)
    (h : r.use = true → real r.lo * sine2 y ≤ 1-x ∧ 1-x ≤ real r.hi * sine2 y) :
    Cap.shape j x ≤ (Glint.weight r q j : ℝ) *
       periodic (Glint.source r q j) (Glint.index r j) y := by
  cases e : r.use
  · simpa [Glint.weight,Glint.source,Glint.index,Glint.special,periodic,e] using Cap.shape_le j hx
  have hv := h e
  have hu := periodic_le j hx h
  fin_cases j
  · simpa [Glint.weight,Glint.source,Glint.index,Glint.special,e] using hu
  · simpa [Glint.weight,Glint.source,Glint.index,Glint.special,e,periodic,
      Glint.shift,signal,wave,Cap.shape,mul_comm x] using
        middle hx (show 0 ≤ sine2 y from sq_nonneg _)
          (show (0:ℝ) < q by exact_mod_cast hq) (shift_le r q) hv.1 hv.2
  · simpa [Glint.weight,Glint.source,Glint.index,Glint.special,e] using hu

theorem angular {f z : Fast.Word} {T : Tilt} {R : Frame} (hR : Interior R)
    (hf : f.interval.Holds (rect T.rot R).1)
    (hz : z.interval.Holds (Hats.height R)) {q : ℚ} (hq : 0 < q) (j : Fin 3) :
    Cap.shape j (Phase.x R^2) ≤ (Glint.weight (Glint.ratios f z) q j : ℝ) *
      periodic (Glint.source (Glint.ratios f z) q j)
        (Glint.index (Glint.ratios f z) j) (rect T.rot R).2 := by
  have hx : Phase.x R^2 ∈ Icc 0 1 := by rw [← longitude_eq]; exact Cap.cos_bound _
  apply sharp hx hq
  let a := Fast.Word.one.sub (f.prod f)
  let b := Fast.Word.one.sub (z.prod z)
  let r := a.prod b.positive
  let y := (rect T.rot R).2
  intro h
  have hb : 0 < b.interval.a := of_decide_eq_true h
  have ha : a.interval.Holds (1-(rect T.rot R).1^2) := by
    simp only [a,Fast.Word.sub_ok,Fast.Word.prod_ok,Fast.Word.one_ok,sq]
    exact one_ok.sub (hf.mul hf)
  have hc : b.interval.Holds (1-Hats.height R^2) := by
    simp only [b,Fast.Word.sub_ok,Fast.Word.prod_ok,Fast.Word.one_ok,sq]
    exact one_ok.sub (hz.mul hz)
  have g := ha.mul (holds_positive hc hb)
  have h₀ : 0 ≤ sine2 y := sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right g.1 h₀
  have h₂ := mul_le_mul_of_nonneg_right g.2 h₀
  dsimp only [y] at h₁ h₂
  rw [ratio_id T hR] at h₁ h₂
  change real (max 0 r.a) * _ ≤ _ ∧ _ ≤ real (max 0 r.b) * _
  simp only [r,Fast.Word.a_ok,Fast.Word.b_ok,Fast.Word.prod_ok,Fast.Word.positive_ok,real_max,real_zero]
  refine ⟨?_,
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_right ..) h₀)⟩
  rw [max_mul_of_nonneg _ _ h₀,zero_mul]
  exact max_le (sub_nonneg.mpr hx.2) h₁


end Glow
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
