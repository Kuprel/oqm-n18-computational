import N18.Majority.SphericalHeight

/-! # Radial integration on functions of absolute height -/
noncomputable section
namespace N18.Majority.Spherical
open MeasureTheory
open Radial (E lengthMass length_nonneg lengthMass_int meanLength total twins_closed twins_at twins_int)
open Harmonic (Z Z_nn Z_le)

def MatchesHeight (f : ℝ → ℝ) : Prop :=
  Integrable (fun x => lengthMass x * f (Z x)) ∧
    (∫ x, lengthMass x * f (Z x)) = 2 * total pole * height f

theorem matches_adequate : Adequate MatchesHeight := by
  constructor
  · intro c
    refine ⟨lengthMass_int.mul_const c,?_⟩
    rw [integral_mul_const,meanLength,height.fixed]
  · intro f g hf hg
    unfold MatchesHeight
    simp only [mul_add]
    refine ⟨hf.1.add hg.1,?_⟩
    rw [integral_add hf.1 hg.1,hf.2,hg.2,height.add,mul_add]
  · intro c f hf
    unfold MatchesHeight
    simp only [mul_left_comm (lengthMass _) c]
    refine ⟨hf.1.const_mul c,?_⟩
    rw [integral_const_mul,hf.2,height.mul,mul_left_comm]
  · intro b h k
    have e (x : E) : lengthMass x * max (Z x-b) 0 = Radial.twins pole b x :=
      (twins_at h x).symm
    unfold MatchesHeight
    simp only [e]
    refine ⟨twins_int _ _,?_⟩
    rw [twins_closed h k,hinge_mean h k]
    ring

theorem height_compare {g f : ℝ → ℝ} {η : ℝ}
    (h : ∀ z, 0 ≤ z → z ≤ 1 → |g z - f z| ≤ η) :
    |height g - height f| ≤ η := by
  rw [← height.sub,height_eq]
  exact longitude.bound fun x => h _ (Int.fract_nonneg x) (Int.fract_lt_one x).le

theorem radial_compare {F G : E → ℝ} {η a b : ℝ} (hF : Integrable F) (hG : Integrable G)
    (rF : (∫ x, F x) = 2 * total pole * a) (rG : (∫ x, G x) = 2 * total pole * b)
    (h : ∀ x, |F x - G x| ≤ lengthMass x * η) : |a - b| ≤ η := by
  have k : |∫ x, F x - G x| ≤ ∫ x, lengthMass x * η :=
    abs_integral_le_integral_abs.trans
      (integral_mono (hF.sub hG).abs (lengthMass_int.mul_const _) h)
  have p : 0 < 2 * total pole := mul_pos (by norm_num) (Radial.total_pos pole)
  rw [integral_sub hF hG,integral_mul_const,meanLength,rF,rG,← mul_sub,
    abs_mul,abs_of_pos p] at k
  exact (mul_le_mul_iff_right₀ p).mp k

/-- It is enough to compare with finitely many angular samples at a time.
The error can be controlled before either integration is performed. -/
theorem transfer {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ ε : ℝ, 0 < ε → ∃ F : E → ℝ, Integrable F ∧
      (∫ x, F x) = 2 * total pole * a ∧
      ∀ x, |lengthMass x * f (Z x) - F x| ≤ lengthMass x * ε) :
    height f = a := by
  apply eq_of_abs_sub_le_all
  intro ε he
  have hv : 0 < ε/3 := by positivity
  obtain ⟨g,hg,k⟩ := approximate matches_adequate hf hv
  obtain ⟨F,hF,rF,v⟩ := h _ hv
  have l : |height f - height g| ≤ ε/3 := by
    rw [abs_sub_comm]
    exact height_compare k
  have r : |height g - a| ≤ ε/3 + ε/3 := by
    refine radial_compare hg.1 hF hg.2 rF fun x => ?_
    rw [mul_add]
    refine (abs_sub_le _ (lengthMass x * f (Z x)) _).trans (add_le_add ?_ (v x))
    rw [← mul_sub,abs_mul,abs_of_nonneg (length_nonneg x)]
    exact mul_le_mul_of_nonneg_left (k _ (Z_nn x) (Z_le x)) (length_nonneg x)
  exact (abs_sub_le _ (height g) _).trans ((add_le_add l r).trans_eq (by ring))

#print axioms transfer
end N18.Majority.Spherical
