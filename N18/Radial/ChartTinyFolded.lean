import N18.Radial.ChartTinyReflected

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole Cap

theorem lift {A : Set Table} {F : Table → ℝ} (s b : Bool) (S : Strip)
    (hs : complete S) (i : Axis) {l u H M P Q δ : ℝ}
    (hl : l ≤ u) (hn : 0 ≤ H) (hq : 0 ≤ Q) (hd : 0 ≤ δ)
    (hm : S.weight * (1+8*δ) * H ≤ M)
    (D : ℝ × ℝ → ℝ) (mc : Measurable D)
    (bd : ∀ p, D p ∈ Icc (0:ℝ) 1)
    (pr : ∀ R ∈ S.band l u,
      D (rect S.D R) + D ((rect S.D R).1,1-S.angle R) ≤ 2*H)
    (h : ∀ x ∈ A, ∃ R ∈ S.band l u, x = tag s b R ∧
      F x ≤ D (rect S.D R)*(wave i (S.angle R)+δ)*max 0 (P-Q*(S.y R-l))) :
    Major A F (mean i.2*(M*gain P Q (u-l))/2) := by
  let G (x : ℝ) := max 0 (P-Q*(x-l))
  let J (y : ℝ) := wave i y + δ
  have g0 (x : ℝ) : 0 ≤ G x := le_max_left _ _
  have j0 (y : ℝ) : 0 ≤ J y := add_nonneg (wave_nn _ _) hd
  have mg : Measurable G := by unfold G; fun_prop
  have hj : Continuous J := (wave_cts i).add continuous_const
  have ig : Integrable (fun R => G (S.y R)) uniform :=
    continuous_integrable ((show Continuous G by unfold G; fun_prop).comp S.y_cont)
  have iG : Integrable (fun R => G (S.y R) * J (S.angle R)) uniform := by
    apply (ig.mul_const (1/2 + δ)).mono'
      ((mg.comp S.y_cont.measurable).mul (hj.measurable.comp S.angle_meas)).aestronglyMeasurable
    refine ae_of_all _ fun R => ?_
    change ‖G (S.y R) * J (S.angle R)‖ ≤ G (S.y R)*(1/2+δ)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (g0 _) (j0 _))]
    exact mul_le_mul_of_nonneg_left (add_le_add (wave_le _ _) le_rfl) (g0 _)
  let W := fun p : ℝ × ℝ => D p * (G (S.σ * (S.k*p.1-S.r)) * J p.2)
  have mw : Measurable W := mc.mul ((mg.comp (by fun_prop)).mul (hj.measurable.comp measurable_snd))
  have iw (y : Frame → ℝ) (hy : Measurable y) (e : ∀ R, J (y R) = J (S.angle R)) :
      Integrable (fun R => W ((rect S.D R).1,y R)) uniform := by
    apply iG.mono' (mw.comp ((rect_meas S.D).fst.prodMk hy)).aestronglyMeasurable
    refine ae_of_all _ fun R => ?_
    change ‖D _ * (G (S.y R)*J (y R))‖ ≤ G (S.y R)*J (S.angle R)
    rw [e R,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bd _).1 (mul_nonneg (g0 _) (j0 _)))]
    exact mul_le_of_le_one_left (mul_nonneg (g0 _) (j0 _)) (bd _).2
  have eq (R : Frame) : J (1-S.angle R) = J (S.angle R) := by
    simp only [J,wave_eq,mul_sub,mul_one,Real.cos_pi_sub,neg_sq]
  have ih : Integrable (fun R => W (rect S.D R)) uniform := iw _ S.angle_meas (fun _ => rfl)
  refine Major.tile s b _ (S.band_meas l u) _ ih
    (fun R => mul_nonneg (bd _).1 (mul_nonneg (g0 _) (j0 _))) ?_ ?_
  · intro x hx
    obtain ⟨R,hr,e,f⟩ := h x hx
    refine ⟨R,hr,e,?_⟩
    change _ ≤ D (rect S.D R)*(G (S.y R)*J (S.angle R))
    unfold G J
    rwa [mul_comm (max _ _),← mul_assoc]
  refine le_trans (pair_bound S hs l u mw ih (iw _ (measurable_const.sub S.angle_meas) eq)
    (iG.const_mul H) ?_) ?_
  · intro R hR
    change D (rect S.D R)*(G (S.y R)*J (S.angle R)) +
      D ((rect S.D R).1,1-S.angle R)*(G (S.y R)*J (1-S.angle R)) ≤
      2*(H*(G (S.y R)*J (S.angle R)))
    rw [eq,← add_mul,← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right (pr R hR) (mul_nonneg (g0 _) (j0 _))
  have unit : unitLaw.real univ = 1 := by
    rw [unitLaw,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
      Real.volume_real_Icc_of_le zero_le_one,sub_zero]
  have hw : Integrable (wave i) unitLaw := (wave_cts i).integrableOn_Icc
  have hjm : (∫ y, J y ∂unitLaw) = mean i.2 + δ := by
    unfold J
    rw [integral_add hw (integrable_const _),wave_mean,integral_const,unit,smul_eq_mul,one_mul]
  rw [integral_const_mul,avg S hs mg hj.measurable,hjm]
  have h0 := S.excess (P := P) (S.band_meas l u) (Set.Subset.refl _) hl hq
  change 2 * (∫ R in S.band l u, G (S.y R) ∂uniform) ≤ _ at h0
  have lo : mean i.2 + δ ≤ mean i.2*(1+8*δ) := by
    linarith only [mul_le_mul_of_nonneg_right (mean_low i.2) hd]
  have h1 := mul_le_mul h0 lo (add_nonneg (mean_pos _).le hd)
    (mul_nonneg S.weight_nn (gain_nn (P := P) hq (sub_nonneg.mpr hl)))
  linarith only [mul_le_mul_of_nonneg_left h1 hn,
    mul_le_mul_of_nonneg_right hm (mul_nonneg (mean_pos i.2).le (gain_nn (P := P) hq (sub_nonneg.mpr hl)))]


end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
