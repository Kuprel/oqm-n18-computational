import N18.Radial.ChartTinyArchVertex

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

theorem maximum_ok {l h v r z : ℤ} {gs : List Control} (h₀ : 0 ≤ r)
    (h₁ : 0 ≤ Rank.maximum l h v gs r) (h₂ : Rank.maximum l h v gs r ≤ z) :
    r ≤ z ∧ ∀ g ∈ gs, 0 ≤ Rank.bound l h g.a (g.b*v) ∧ Rank.bound l h g.a (g.b*v) ≤ z := by
  induction gs generalizing r with
  | nil => exact ⟨h₂,fun g hg => by simp at hg⟩
  | cons g gs ih =>
    rw [Rank.maximum] at h₁ h₂
    split at h₁
    · next hg =>
      rw [if_pos hg] at h₂
      obtain ⟨hz,ht⟩ := ih (le_trans h₀ (le_max_right ..)) h₁ h₂
      refine ⟨le_trans (le_max_right ..) hz,fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl|he
      · exact ⟨hg,le_trans (le_max_left ..) hz⟩
      exact ht _ he
    omega

def safe (d v w z x y b : ℝ) := d*x*y + v*(x+y) ≤ w*b + z

def Protected (l h v z : ℤ) (g : Control) :=
  0 ≤ Rank.bound l h g.a (g.b*v) ∧ Rank.bound l h g.a (g.b*v) ≤ z

theorem protects {l h v z w d x y b : ℤ} {t : ℝ}
    (ht : 0 ≤ t) (hl : (l:ℝ) ≤ t) (hh : 0 < h → t ≤ (h:ℝ))
    (g : Protected l h v z (Rank.make w d x y b)) :
    safe d ((v:ℝ)*TinyNative.Delta.scale*t) ((w:ℝ)*TinyNative.Delta.scale) ((z:ℝ)*TinyNative.Delta.scale^2*t^2) x y b := by
  have u := within g.1 g.2 ht hl hh
  simp only [Rank.make,Int.cast_mul,Int.cast_sub,Int.cast_add] at u
  unfold safe
  linarith only [u]

theorem interpolate {d v w z x y b f g a : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 1)
    (h₀ : safe d v w z x x b) (h₁ : safe d v w z x y f) (h₂ : safe d v w z y y g) :
    safe d v w z ((1-a)*x+a*y) ((1-a)*x+a*y)
      ((1-a)^2*b + 2*(1-a)*a*f + a^2*g) := by
  unfold safe at *
  linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg (1-a)),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sub_nonneg.mpr hb) ha),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)]

theorem widen {d v w z x y b c : ℝ}
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (h : x ≤ y) (hb : b ≤ c) (g : safe d v w z y y b) :
    safe d v w z x x c :=
  le_trans (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left h hd) h hx (mul_nonneg hd (hx.trans h)))
    (mul_le_mul_of_nonneg_left (add_le_add h h) hv))
    (le_trans g (add_le_add (mul_le_mul_of_nonneg_left hb hw) le_rfl))

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
