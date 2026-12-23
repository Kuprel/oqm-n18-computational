import N18.Radial.SchurCost
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace N18.Interpolation.Schur
open MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- If the selected part of every initial interval has mass at most the
interval length times a fixed weight, its first moment above a threshold
is bounded below by filling the leftmost interval of the same mass. -/
theorem fiber_moment {u : X → ℝ} {w n z : ℝ} (hu : Integrable u μ) (hz : 0 ≤ z)
    (hm : μ.real univ = w*n) (limit : ∀ t : ℝ, 0 ≤ t → μ.real {i | u i < t} ≤ w*t) :
    w*(max 0 (n-z))^2 ≤ 2 * ∫ i, max 0 (u i-z) ∂μ := by
  let r := max 0 (n-z)
  have hr : 0 ≤ r := le_max_left _ _
  let k (i : X) := max 0 (u i-z)
  have hk : Integrable k μ :=
    (integrable_const (0:ℝ)).sup (hu.sub (integrable_const z))
  let v (i : X) := min (k i) r
  have hv : Integrable v μ := hk.inf (integrable_const r)
  have hle : (∫ i, v i ∂μ) ≤ ∫ i, k i ∂μ := integral_mono hv hk (fun _ => min_le_left _ _)
  have nn : 0 ≤ᵐ[μ] v := ae_of_all _ fun i => le_min (le_max_left _ _) hr
  have bd : v ≤ᵐ[μ] fun _ => r := ae_of_all _ fun i => min_le_right _ _
  let g (s : ℝ) := μ.real {i | s ≤ v i}
  have hg : Antitone g := fun _ _ h => measureReal_mono fun _ hi => h.trans hi
  have eq : (∫ i, v i ∂μ) = ∫ t in (0:ℝ)..r, g t := by
    rw [hv.integral_eq_integral_Ioc_meas_le nn bd, intervalIntegral.integral_of_le hr]
  have lb (t : ℝ) (ht : t ∈ Icc 0 r) : w*(r-t) ≤ g t := by
    rcases le_total n z with h|h
    · have he : r = 0 := max_eq_left (sub_nonpos.mpr h)
      rw [ht.1.antisymm (he ▸ ht.2) |>.symm, he,sub_self,mul_zero]
      exact measureReal_nonneg
    have he : r = n-z := max_eq_right (sub_nonneg.mpr h)
    let A := {i | u i < t+z}
    let B := {i | t ≤ v i}
    have hs : univ ⊆ A ∪ B := by
      intro i _
      rcases lt_or_ge (u i) (t+z) with h'|h'
      · exact Or.inl h'
      exact Or.inr (le_min ((le_sub_iff_add_le.mpr h').trans (le_max_right _ _)) ht.2)
    have hb := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le A B)
    rw [hm] at hb
    have ha : μ.real A ≤ w*(t+z) := limit _ (add_nonneg ht.1 hz)
    change w*(r-t) ≤ μ.real B
    rw [he]
    linarith only [hb,ha]
  have hi : IntervalIntegrable (fun t : ℝ => r-t) volume 0 r :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have cmp := intervalIntegral.integral_mono_on hr (hi.const_mul w) hg.intervalIntegrable lb
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun _ : ℝ => r) (g := fun t : ℝ => t)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, integral_id, ← eq] at cmp
  change w*r^2 ≤ 2*∫ i, k i ∂μ
  linarith only [cmp,hle]

/-- The mass may vary on each angular section. It suffices that
the distribution of the radial coordinate is bounded after averaging. -/
theorem fiber_cost {u f : X → ℝ} {w n z a h : ℝ} (hu : Integrable u μ) (hf : Integrable f μ)
    (hz : 0 ≤ z) (ha : 0 ≤ a) (hm : μ.real univ = w*n)
    (limit : ∀ t : ℝ, 0 ≤ t → μ.real {i | u i < t} ≤ w*t)
    (price : ∀ᵐ i ∂μ, h*z + a*max 0 (u i-z) ≤ f i) :
    w*twiceCost a h z n ≤ 2*∫ i, f i ∂μ := by
  have hi : Integrable (fun i => max 0 (u i-z)) μ :=
    (integrable_const (0:ℝ)).sup (hu.sub (integrable_const z))
  have hb := integral_mono_ae ((integrable_const (h*z)).add (hi.const_mul a)) hf price
  simp only [Pi.add_apply] at hb
  rw [integral_add (integrable_const (h*z)) (hi.const_mul _),integral_const,hm,
    smul_eq_mul, integral_const_mul] at hb
  unfold twiceCost
  linarith only [hb, mul_le_mul_of_nonneg_left (fiber_moment hu hz hm limit) ha]

theorem cost_to_square {w n z a h r m f : ℝ}
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hc : w*twiceCost a h z n ≤ 2*f)
    (hq : m*n^2 ≤ twiceCost a h z n) (he : 1 ≤ r*m) :
    (w*n)^2 ≤ w*r*(2*f) := by
  have hb := mul_le_mul_of_nonneg_left hq hw |>.trans hc
  have hp := mul_le_mul_of_nonneg_left hb (mul_nonneg hw hr)
  linarith only [hp,mul_le_mul_of_nonneg_right he (sq_nonneg (w*n))]

theorem cost_to_gain {w n d b z p r f : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (hd : 0 ≤ d)
    (hn : 0 ≤ n) (hz : 0 ≤ z) (hp : p ≤ r)
    (hat : 2*b*d < r → 1/b - 2*d/r ≤ z)
    (hc : w*twiceCost b (2*b) d n ≤ 2*f) :
    2*(w*n*p - f) ≤ w*z*p^2 := by
  linarith only [hc, mul_le_mul_of_nonneg_left (other_capped hb hd hn hz hp hat) hw]

end
end N18.Interpolation.Schur
