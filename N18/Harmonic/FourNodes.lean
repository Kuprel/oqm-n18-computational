import N18.OrbitNodes
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A four-point interpolation on a regular polygon

The shift among four neighboring vertices has mean t, variance 5/12,
and zero third centered moment. Two cubic Taylor estimates therefore
control both cosine moments with the same positive interpolation.
-/

noncomputable section
namespace N18.Harmonic.Angle
open Real Finset

def outer (v : ℝ) := (1-v)*((1-v)^2+1/4)/6
def inner (v : ℝ) := (v^3-2*v^2-v+2+(3*v-2)*(5/12))/2

def blend (v : ℝ) (f : ℝ → ℝ) : ℝ :=
  outer v*f (-1) + inner v*f 0 + inner (1-v)*f 1 + outer (1-v)*f 2

theorem outer_nn {v : ℝ} (hv : v ≤ 1) : 0 ≤ outer v := by
  have := sub_nonneg.mpr hv
  unfold outer
  positivity

theorem inner_nn {v : ℝ} (h : 0 ≤ v) (hv : v ≤ 1) : 0 ≤ inner v := by
  unfold inner
  have h₁ := mul_nonneg h (sq_nonneg (1-v))
  linarith only [hv,h,h₁]

theorem blend_mono {v : ℝ} (h : 0 ≤ v) (hv : v ≤ 1) {f g : ℝ → ℝ}
    (he : ∀ x : ℝ, -1 ≤ x → x ≤ 2 → f x ≤ g x) : blend v f ≤ blend v g := by
  have hv' : 1-v ≤ 1 := by linarith
  unfold blend
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (he _ le_rfl (by norm_num)) (outer_nn hv))
    (mul_le_mul_of_nonneg_left (he 0 (by norm_num) (by norm_num)) (inner_nn h hv)))
    (mul_le_mul_of_nonneg_left (he 1 (by norm_num) (by norm_num)) (inner_nn (by linarith) hv')))
    (mul_le_mul_of_nonneg_left (he _ (by norm_num) le_rfl) (outer_nn hv'))

theorem blend_one (v : ℝ) : outer v + inner v + inner (1-v) + outer (1-v) = 1 := by
  unfold outer inner
  ring

theorem blend_affine (v a b c : ℝ) (f g : ℝ → ℝ) :
    blend v (fun k => a+b*f k+c*g k) = a+b*blend v f+c*blend v g := by
  unfold blend
  have h := congrArg (fun t : ℝ => t*a) (blend_one v)
  linarith only [h]

theorem blend_error {v : ℝ} (h : 0 ≤ v) (hv : v ≤ 1) (f g : ℝ → ℝ)
    (r : ℝ) (he : ∀ x : ℝ, -1 ≤ x → x ≤ 2 → |f x - g x| ≤ r) :
    |blend v f - blend v g| ≤ r := by
  have h₁ := blend_mono h hv (f:=f) (g:=fun x => r + 1*g x + 0*g x) fun x a b => by
    linarith only [(abs_le.mp (he x a b)).2]
  have h₂ := blend_mono h hv (f:=g) (g:=fun x => r + 1*f x + 0*f x) fun x a b => by
    linarith only [(abs_le.mp (he x a b)).1]
  rw [blend_affine] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

def cubic (x d : ℝ) := cos x*(1-d^2/2) - sin x*(d-d^3/6)
def decay (d : ℝ) := 1 - 5*d^2/24

theorem blend_cubic (v x d : ℝ) :
    blend v (fun k => cubic x ((k-v)*d)) = decay d * cos x := by
  unfold cubic blend outer inner decay
  ring

theorem error_cubic (x d : ℝ) (hd : |d| ≤ 1) :
    |cos (x+d)-cubic x d| ≤ |d|^4*(5/96) + |d|^5/100 := by
  rw [cos_add,cubic,show cos x * cos d - sin x * sin d -
      (cos x*(1-d^2/2)-sin x*(d-d^3/6)) =
      cos x * (cos d - (1-d^2/2)) - sin x * (sin d - (d-d^3/6)) by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (cos_bound hd)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (sin_bound hd)

theorem blend_cos {v : ℝ} (h : 0 ≤ v) (hv : v ≤ 1) (x d D : ℝ)
    (hd : 2*|d| ≤ D) (hD : D ≤ 1) :
    |blend v (fun k => cos (x+(k-v)*d)) - decay d * cos x| ≤ D^4*(5/96) + D^5/100 := by
  rw [← blend_cubic v]
  apply blend_error h hv
  intro k hk h'k
  have hm : |(k-v)*d| ≤ D := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩ : |k-v| ≤ 2)
      (abs_nonneg d)).trans hd
  refine (error_cubic x _ (hm.trans hD)).trans ?_
  gcongr

end N18.Harmonic.Angle
