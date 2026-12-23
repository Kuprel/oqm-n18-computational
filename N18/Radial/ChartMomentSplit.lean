import N18.Radial.ChartMomentError

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


structure Split (n k m : ℕ) where
  K : Rect n n
  U : Rect n k
  D : Rect n m
  q : V n
  l : V n
  b : V n
  p : ℝ

namespace Split
variable {n k m : ℕ} (F : Split n k m)

/-- The affine part, before the two squared norms are added. -/
def flat (x : V n) (t : ℝ) :=
  cross F.K x F.b - cross F.K F.b F.b/2 +
    (t - inner F.q F.b) * inner F.l (x-F.b) + F.p * (inner F.q x-t)

def signed (x : V n) (t : ℝ) :=
  F.flat x t + (normSq (pull F.U (x-F.b)) - normSq (pull F.D (x-F.b)))/2

theorem enclose {x : V n} (hs : ∀ i j, F.K i j = F.K j i) {ε : ℝ} (hn : 0 ≤ ε)
    (h : ∀ i j, |F.K i j - model F.U F.D F.q F.l i j| ≤ ε)
    (hx : l1 x ≤ 16) (hb : l1 F.b ≤ 16) :
    cross F.K x x / 2 ≤ F.signed x (inner F.q x) + 512*ε := by
  have hsx : l1 (x-F.b) ≤ 32 := (triangle _ _).trans (by linarith only [hx,hb])
  have h₀ : 0 ≤ l1 (x-F.b) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have g : ε * l1 (x-F.b) * l1 (x-F.b) ≤ ε * 32 * 32 := by gcongr
  have d := (dominated h (x-F.b) (x-F.b)).trans g
  rw [subtract F.K hs,cross_model,dot_sub F.q] at d
  unfold signed flat
  linarith only [d]

theorem between (x : V n) {l t h : ℝ} (ht : t ∈ Icc l h) :
    F.signed x t ≤ max (F.signed x l) (F.signed x h) := by
  unfold signed flat
  rcases le_total F.p (inner F.l (x-F.b)) with hv|hv
  · apply le_max_of_le_right
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hv)]
  · apply le_max_of_le_left
    linarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hv)]
end Split

end Moment
end
end N18.Interpolation.Shells
