import N18.Harmonic.Slopes

/-!
# A common allowance for the two angular moments
-/
noncomputable section
namespace N18.Harmonic.Angle
open Real

def shrink : ℝ := 500000000 / 500000001
def splitScale : ℝ := 1 - 145/100000000000

theorem shrink_pos : 0 < shrink := by norm_num [shrink]
theorem split_pos : 0 < splitScale := by norm_num [splitScale]

theorem guard_term {a b c u v t : ℝ} (hb : |b| ≤ -3*a) (hc : |c| ≤ -3*a)
    (h : 3*(|u|+|v|) ≤ t) : t*a + b*u + c*v ≤ 0 := by
  have ha : 0 ≤ -a := by linarith only [hb,abs_nonneg b]
  have h₁ := (le_abs_self _).trans ((abs_mul b u).le.trans
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
  have h₂ := (le_abs_self _).trans ((abs_mul c v).le.trans
    (mul_le_mul_of_nonneg_right hc (abs_nonneg _)))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h ha]

def approx (D d t : ℝ) : ℝ := cos t / (D * decay d)
def ideal (D d t : ℝ) : ℝ := approx D d t / splitScale
def idealTest (D d : ℝ) (f : Test) (t : ℝ) := f (ideal D d t) (ideal D (2*d) (2*t))

def Close (D d t : ℝ) (r : Ray) :=
  |approx D d t - shrink*r.X| ≤ 7/100000000000 ∧
  |approx D (2*d) (2*t) - shrink*r.Y| ≤ 7/100000000000

theorem round_pay {f : Test} (hf : Supports f) (hg : Guarded f)
    {D d t : ℝ} {r : Ray} (hr : Close D d t r) :
    splitScale * idealTest D d f t ≤ shrink * f r.X r.Y := by
  let x := ideal D d t
  let y := ideal D (2*d) (2*t)
  have ex : splitScale*x = approx D d t := mul_div_cancel₀ _ split_pos.ne'
  have ey : splitScale*y = approx D (2*d) (2*t) := mul_div_cancel₀ _ split_pos.ne'
  obtain ⟨a,b,c,eq,h⟩ := hf x y
  obtain ⟨hb,hc⟩ := hg a b c h
  have he : 3*(|splitScale*x - shrink*r.X| + |splitScale*y - shrink*r.Y|) ≤
      splitScale-shrink := by
    rw [ex,ey]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hr.1 hr.2) (by norm_num : (0:ℝ) ≤ 3)) ?_
    norm_num [splitScale,shrink]
  change splitScale * f x y ≤ _
  rw [eq]
  linarith only [guard_term hb hc he,mul_le_mul_of_nonneg_left (h r.X r.Y) shrink_pos.le]

theorem blend_scale (v x d D : ℝ) :
    splitScale * blend v (fun k => ideal D d (x+(k-v)*d)) =
    blend v (fun k => cos (x+(k-v)*d)) / (D*decay d) := by
  unfold blend ideal approx
  rw [mul_add,mul_add,mul_add]
  simp only [mul_left_comm splitScale (outer _),mul_left_comm splitScale (inner _),
    mul_div_cancel₀ _ split_pos.ne']
  ring

theorem move_error {D d v : ℝ} (hD : 1 ≤ D) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (x b e : ℝ) (hd : 2*|d| ≤ b) (hb : b ≤ 9/1000) (he : 0 ≤ e)
    (ht : b^4*(5/96) + b^5/100 ≤ e*(999/1000)) :
    |cos x / D - splitScale * blend v (fun k => ideal D d (x+(k-v)*d))| ≤ e := by
  have h₁ : 999/1000 ≤ decay d := by
    have h₂ : |d| ≤ 9/2000 := by linarith only [hd,hb]
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at h₃
    unfold decay
    linarith only [h₃]
  have h₂ : 0 < decay d := by linarith
  have h₃ : 0 < D := by linarith
  have h₄ := ht.trans (mul_le_mul_of_nonneg_left
    (h₁.trans (le_mul_of_one_le_left h₂.le hD)) he)
  rw [blend_scale,show cos x / D = decay d*cos x / (D*decay d) by field_simp,
    ← sub_div,abs_div,abs_of_pos (mul_pos h₃ h₂),div_le_iff₀ (mul_pos h₃ h₂),abs_sub_comm]
  exact (blend_cos hv hv' x d b hd (by linarith)).trans h₄

def actualTest (D : ℝ) (f : Test) (t : ℝ) := f (cos t / D) (cos (2*t)/D)

theorem move_pay {D d v : ℝ} (hD : 1 ≤ D) (hd : |d| ≤ 9/4000)
    (hv : 0 ≤ v) (hv' : v ≤ 1) {f : Test} (hf : Supports f) (hg : Guarded f) (t : ℝ) :
    actualTest D f t ≤ splitScale * blend v (fun k => idealTest D d f (t+(k-v)*d)) := by
  let X (k : ℝ) := ideal D d (t+(k-v)*d)
  let Y (k : ℝ) := ideal D (2*d) (2*(t+(k-v)*d))
  obtain ⟨a,b,c,eq,h⟩ := hf (cos t / D) (cos (2*t)/D)
  obtain ⟨h₁,h₂⟩ := hg a b c h
  have ex : |cos t / D - splitScale * blend v X| ≤ 3/100000000000 :=
    move_error hD hv hv' t (9/2000) _ (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have ey : |cos (2*t) / D - splitScale * blend v Y| ≤ 36/100000000000 := by
    have h₂ : 2*|2*d| ≤ 9/1000 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
    simpa only [Y,show ∀ k, 2*(t+(k-v)*d) = 2*t+(k-v)*(2*d) by intros;ring] using
      move_error hD hv hv' (2*t) (9/1000) (36/100000000000) h₂ le_rfl (by norm_num) (by norm_num)
  have h₃ := guard_term h₁ h₂ ((mul_le_mul_of_nonneg_left (add_le_add ex ey)
    (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num [splitScale] : _ ≤ 1-splitScale))
  have h₄ := blend_mono hv hv' (f:=fun k => a+b*X k+c*Y k) (g:=fun k => f (X k) (Y k))
    (fun k _ _ => h (X k) (Y k))
  rw [blend_affine] at h₄
  unfold actualTest
  rw [eq]
  change _ ≤ splitScale * blend v (fun k => f (X k) (Y k))
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ split_pos.le]

end N18.Harmonic.Angle
