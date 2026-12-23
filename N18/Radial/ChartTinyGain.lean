import N18.Radial.ChartTinyStrip
import N18.Radial.SchurFiber

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Schur


/-- Twice the integral of the positive part of `P-Q*t` over `[0,L]`.
When P and Q are nonnegative, its graph consists of a truncated rising
quadratic followed by a line as P increases. -/
def gain (P Q L : ℝ) :=
  if Q = 0 then 2*(max 0 P)*L
  else ((max 0 P)^2 - (max 0 (P-Q*L))^2)/Q

theorem gain_bound {P Q L n : ℝ} (hq : 0 ≤ Q) (hn : n ∈ Icc 0 L) :
    2*P*n - Q*n^2 ≤ gain P Q L := by
  rcases hq.eq_or_lt with e|e
  · rw [gain,if_pos e.symm,← e,zero_mul,sub_zero]
    have h := mul_le_mul (le_max_right (0:ℝ) P) hn.2 hn.1 (le_max_left _ _)
    linarith only [h]
  rw [gain,if_neg e.ne',le_div_iff₀ e]
  have hu := mul_le_mul_of_nonneg_left hn.2 e.le
  have h0 := mul_nonneg e.le hn.1
  rcases le_total P 0 with he|he
  · rw [max_eq_left he,max_eq_left (by linarith only [hu,h0,he] : P-Q*L ≤ 0)]
    have h := mul_nonpos_of_nonpos_of_nonneg he hn.1
    have h' : 2*P*n - Q*n^2 ≤ 0 := by linarith only [h,mul_nonneg e.le (sq_nonneg n)]
    simpa only [zero_pow (by decide : 2 ≠ 0),sub_zero] using
      mul_nonpos_of_nonpos_of_nonneg h' e.le
  rw [max_eq_right he]
  have h : (max 0 (P-Q*L))^2 ≤ (P-Q*n)^2 := by
    rcases le_total (P-Q*L) 0 with q|q
    · rw [max_eq_left q,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_right q]
    exact pow_le_pow_left₀ q (sub_le_sub_left hu _) _
  linarith only [h]

theorem gain_nn {P Q L : ℝ} (hq : 0 ≤ Q) (hl : 0 ≤ L) : 0 ≤ gain P Q L := by
  simpa using gain_bound (P := P) hq (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl,hl⟩)

namespace Strip
variable (S : Strip) {A : Set Frame} {a b : ℝ}

/-- Equivalent radial length of any selection of the strip. This also
treats a zero-width angular interval. -/
theorem length (h : A ⊆ S.band a b) (hab : a ≤ b) :
    ∃ n ∈ Icc (0:ℝ) (b-a), (uniform.restrict A).real univ = S.weight*n := by
  rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]
  have hm := (measureReal_mono h).trans (S.mass hab)
  rcases S.weight_nn.eq_or_lt with e|e
  · rw [← e,zero_mul] at hm
    exact ⟨0,⟨le_rfl,sub_nonneg.mpr hab⟩,by rw [mul_zero]; exact hm.antisymm measureReal_nonneg⟩
  exact ⟨uniform.real A / S.weight,⟨div_nonneg measureReal_nonneg e.le,
    (div_le_iff₀ e).mpr (by rw [mul_comm]; exact hm)⟩,(mul_div_cancel₀ _ e.ne').symm⟩

theorem affine (hm : MeasurableSet A) (h : A ⊆ S.band a b) (hab : a ≤ b)
    {P Q : ℝ} (hq : 0 ≤ Q) {f : Frame → ℝ} (hf : IntegrableOn f A uniform)
    (hd : ∀ᵐ i ∂uniform.restrict A, f i ≤ P-Q*(S.y i-a)) :
    2*∫ i in A, f i ∂uniform ≤ S.weight * gain P Q (b-a) := by
  obtain ⟨n,hn,he⟩ := S.length h hab
  have hi : Integrable (fun i => S.y i-a) (uniform.restrict A) :=
    (S.y_int.sub (integrable_const a)).integrableOn
  have low := fiber_moment hi (le_refl (0:ℝ)) he (S.distribution h)
  have eq : (∫ i in A, max 0 (S.y i-a-0) ∂uniform) = ∫ i in A, S.y i-a ∂uniform := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm] with i hi
    rw [sub_zero,max_eq_right (sub_nonneg.mpr (h hi).1.1)]
  rw [eq,sub_zero,max_eq_right hn.1] at low
  have hb := integral_mono_ae hf ((integrable_const P).sub (hi.const_mul Q)) hd
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (integrable_const P) (hi.const_mul _),integral_const,he,
      smul_eq_mul,integral_const_mul] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gain_bound hq hn) S.weight_nn)
  linarith only [hb,mul_le_mul_of_nonneg_left low hq]

end Strip

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
