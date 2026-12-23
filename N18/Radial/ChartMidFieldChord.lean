import N18.Radial.ChartMidFields
import N18.Radial.ChartMidAngular

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace Cosine
open Mesh

variable {a b s : ℝ}

theorem series_chord (h : a ≤ b) (hs : s ∈ Icc (0:ℝ) 1) (n : ℕ) (p : Power.P) :
    |series (blend s a b) n p - blend s (series a n p) (series b n p)| ≤
      (second n p:ℝ) * (b-a)^2 / 8 := by
  induction p generalizing n with
  | nil => simp [series,second,blend]
  | cons c p ih =>
    have u := mul_le_mul_of_nonneg_left (Mesh.wave_error h hs (n:ℝ)) (abs_nonneg (c:ℝ))
    have v := ih (n+1)
    rw [← abs_mul] at u
    rw [Nat.cast_add,Nat.cast_one] at v
    have e := (abs_add_le _ _).trans (add_le_add u v)
    simp only [series,second,Rat.cast_add,Rat.cast_mul,Rat.cast_abs,Rat.cast_pow,
      Rat.cast_natCast,Int.cast_natCast,Mesh.waveError,blend] at e ⊢
    ring_nf at e ⊢
    exact e

theorem Good.chord {F : Family} (h : Good F) (v : Bool) (ha : a ≤ b)
    (hs : s ∈ Icc (0:ℝ) 1) {z : ℝ} (hz : |z| ≤ 1) :
    |field F v (blend s a b) z - blend s (field F v a z) (field F v b z)| ≤
      1024*(b-a)^2/8 := by
  have t (j) := series_chord ha hs 0 (F v j)
  have q (j) : (second 0 (F v j):ℝ) ≤ 512 := by
    exact_mod_cast (of_decide_eq_true (h v j)).2.2
  have k (j) := (t j).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (q j) (sq_nonneg _)) (by norm_num))
  have u := (mul_le_of_le_one_left (abs_nonneg _) hz).trans (k true)
  rw [← abs_mul] at u
  have e := (abs_add_le _ _).trans (add_le_add (k false) u)
  simp only [Nat.cast_zero] at e
  unfold field blend
  unfold blend at e
  ring_nf at e ⊢
  exact e

end Cosine

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
