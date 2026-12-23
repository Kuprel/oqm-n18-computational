import N18.Radial.IntegralBalance
import N18.Balance

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def east (R : Frame) := lin first (sample R)
def north (R : Frame) := lin second (sample R)

theorem east_cont : Continuous east := (continuous_lin first).comp sample_cont
theorem north_cont : Continuous north := (continuous_lin second).comp sample_cont

theorem sq_sample (R : Frame) : east R ^ 2 + north R ^ 2 + zed R ^ 2 = 1 := by
  rw [east,north,zed,lin_square,sample_unit,one_pow]

def axis (R : Frame) : Direction := ⟨east R,north R,zed R,sq_sample R⟩

theorem proj (w : Direction) (R : Frame) : dot w (axis R) = lin w (sample R) := by
  simp [dot,axis,east,north,zed,first,second,pole,lin,vec,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem obs : Observable axis := by
  refine ⟨fun w => ?_,zed_cont.measurable⟩
  simp_rw [proj]
  exact ((continuous_lin w).comp sample_cont).measurable

def corr (x y : E) (F : ℝ → ℝ → ℝ) :=
  ∫ R, F ⟪x,sample R⟫_ℝ ⟪y,sample R⟫_ℝ ∂uniform

theorem corr_move (L : Frame) (x y : E) (F : ℝ → ℝ → ℝ) :
    corr (L x) (L y) F = corr x y F := by
  unfold corr
  rw [← reorient L (fun u => F ⟪L x,u⟫_ℝ ⟪L y,u⟫_ℝ)]
  simp only [L.inner_map_map]

theorem corr_fixed {x x' y : E} (F : ℝ → ℝ → ℝ)
    (hx : ‖x‖ = ‖x'‖) (he : ⟪x,y⟫_ℝ = ⟪x',y⟫_ℝ) :
    corr x y F = corr x' y F := by
  let L := (ℝ ∙ (x-x'))ᗮ.reflection
  have h1 : L x = x' := Submodule.reflection_sub hx
  have h2 : L y = y := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by rw [inner_sub_left,he,sub_self]))
  rw [← corr_move L x y F,h1,h2]

def flat (t s : ℝ) := s • vec first + t • vec pole

theorem flat_unit (t s : ℝ) (hs : s^2+t^2 = 1) : ‖flat t s‖ = 1 := by
  have h : ‖flat t s‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [flat,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      vec_inner,dot_self]
    norm_num [dot,first,pole]
    nlinarith only [hs]
  nlinarith only [h,norm_nonneg (flat t s)]

theorem flat_pole (t s : ℝ) : ⟪flat t s,vec pole⟫_ℝ = t := by
  simp only [flat,inner_add_left,real_inner_smul_left,vec_inner]
  norm_num [dot,first,pole]

theorem flatten (w v : Direction) {s : ℝ} (hs : s^2 + dot w v ^ 2 = 1)
    (F : ℝ → ℝ → ℝ) :
    (∫ R, F (dot w (axis R)) (dot v (axis R)) ∂uniform) =
    ∫ R, F (s*east R+dot w v*zed R) (zed R) ∂uniform := by
  let L := (ℝ ∙ (vec v-vec pole))ᗮ.reflection
  have hv : L (vec v) = vec pole :=
    Submodule.reflection_sub ((vec_norm v).trans (vec_norm pole).symm)
  have hn : ‖L (vec w)‖ = ‖flat (dot w v) s‖ := by rw [L.norm_map, vec_norm,flat_unit _ _ hs]
  have he : ⟪L (vec w),vec pole⟫_ℝ = ⟪flat (dot w v) s,vec pole⟫_ℝ := by
    rw [flat_pole,← hv,L.inner_map_map,vec_inner]
  simp_rw [proj]
  change corr (vec w) (vec v) F = _
  rw [← corr_move L _ _ _,hv,corr_fixed F hn he]
  simp only [corr,flat,inner_add_left,real_inner_smul_left,east,zed,lin]

theorem flatten_exists (w v : Direction) : ∃ s : ℝ, s^2 + dot w v ^ 2 = 1 := by
  obtain ⟨hl,hr⟩ := dot_bounds w v
  refine ⟨Real.sqrt (1-dot w v ^ 2),?_⟩
  rw [Real.sq_sqrt (by nlinarith only [hl,hr]),sub_add_cancel]

theorem linear : LinearMoment uniform axis := by
  intro w v
  let t := dot w v
  obtain ⟨s,hs⟩ := flatten_exists w v
  have hn : (-s)^2+t^2 = 1 := by rw [neg_sq];exact hs
  let h (a : ℝ) (R : Frame) := (a*east R+t*zed R)*sign (bit (zed R))
  have hi (a : ℝ) : Integrable (h a) uniform :=
    sign_integrable (continuous_integrable
      ((continuous_const.mul east_cont).add (continuous_const.mul zed_cont)))
      (bit_meas.comp zed_cont.measurable)
  have eq (a : ℝ) (ha : a^2+t^2 = 1) :
      (∫ R, dot w (axis R)*sign (hemisphere axis v R) ∂uniform) =
      ∫ R, h a R ∂uniform := flatten w v ha (fun x z => x*sign (bit z))
  have hp (R) : h s R+h (-s) R = 2*t*|zed R| := by
    unfold h
    rw [← bit_sign]
    ring
  have e := integral_add (hi s) (hi (-s))
  simp_rw [hp] at e
  rw [integral_const_mul,abs_mean,← eq s hs,← eq (-s) hn] at e
  unfold t at e
  linarith only [e]

end
end N18.Interpolation.LabelLaw.Ball
