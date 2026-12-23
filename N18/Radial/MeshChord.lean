import N18.Radial.JointDual
import N18.Radial.Chord

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real

/-- The chord error with the endpoint values kept separate. -/
theorem chord {g : ℝ → ℝ} {a b t K : ℝ} (h : Chord.Support g K a b) (hk : 0 ≤ K)
    (hab : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) :
    g (blend t a b) ≤ blend t (g a) (g b) + K * (b-a)^2 / 8 := by
  have hn : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h₀ := ht.1
  have hi : blend t a b ∈ Icc a b := by
    unfold blend
    exact ⟨by linarith only [mul_nonneg h₀ (sub_nonneg.mpr hab)],
      by linarith only [mul_nonneg hn (sub_nonneg.mpr hab)]⟩
  obtain ⟨f,d,e,hf,fa,fb,hc,hd⟩ := h _ hi
  have cv := (Chord.corrected hc hd).2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    hn h₀ (by ring)
  simp only [smul_eq_mul] at cv
  have hp : 0 ≤ K * (b-a)^2 * (2*t-1)^2 := by positivity
  rw [hf]
  unfold blend
  linarith only [cv, hp, mul_le_mul_of_nonneg_left fa hn, mul_le_mul_of_nonneg_left fb h₀]

def waveError (a b t k : ℝ) :=
  cos (k * blend t a b) - blend t (cos (k*a)) (cos (k*b))

theorem signed_cos {a b k s : ℝ} (hs : |s| ≤ 1) :
    Chord.Support (fun x => s * cos (k*x)) (k^2) a b := by
  intro x _
  refine ⟨fun y => s * cos (k*y),fun y => s * (-sin (k*y) * k),fun y => -(s * cos (k*y)) * k^2,
    rfl,le_rfl,le_rfl,by fun_prop,?_⟩
  intro y _
  have hy : HasDerivAt (fun z : ℝ => k*z) k y := by
    simpa using (hasDerivAt_id' y).const_mul k
  refine ⟨hy.cos.const_mul s,?_,?_⟩
  · convert ((hy.sin.neg).mul_const k).const_mul s using 1
    all_goals first | rfl | ring
  · have hu : s * cos (k*y) ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans
        (by simpa using hs)
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg k)]

theorem wave_error {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) (k : ℝ) :
    |waveError a b t k| ≤ k^2 * (b-a)^2 / 8 := by
  have h (s : ℝ) (hs : |s| ≤ 1) := chord (signed_cos (k:=k) hs) (sq_nonneg k) hab ht
  unfold waveError blend
  have u := h 1 (by norm_num)
  have l := h (-1) (by norm_num)
  unfold blend at u l
  exact abs_le.mpr ⟨by linarith only [l],by linarith only [u]⟩

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
