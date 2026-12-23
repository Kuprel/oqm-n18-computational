import N18.Radial.ChartMomentRadius

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k : ℕ}

def image (K : Rect n n) (U : Rect n k) : Rect k k :=
  fun i j => ∑ a, ∑ b, U a i * K a b * U b j

theorem image_cross (K : Rect n n) (U : Rect n k) (x : V k) :
    cross (image K U) x x = cross K (act U x) (act U x) := by
  have e : act (image K U) x = pull U (act K (act U x)) := by
    funext i
    simp only [act,inner,image,pull,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
  rw [cross,e,← commute,inner_comm]
  rfl

theorem image_symm {K : Rect n n} (h : ∀ a b, K a b = K b a) (U : Rect n k)
    (i j : Fin k) : image K U i j = image K U j i := by
  unfold image
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h b a]
  ring

theorem gershgorin {K : Rect n n} (h : ∀ a b, K a b = K b a)
    {L : ℝ} (hL : ∀ i, ∑ j, |K i j| ≤ L) (x : V n) :
    cross K x x ≤ L * normSq x := by
  let f := fun i j => |K i j| * x i ^ 2
  have bound : ∑ i, ∑ j, f i j ≤ L * normSq x := by
    rw [normSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [f,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hL i) (sq_nonneg _)
  have eq : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  have b : 2*cross K x x ≤ (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := by
    simp only [cross,inner,act,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    unfold f
    rw [h j i]
    rcases le_total 0 (K i j) with e|e
    · rw [abs_of_nonneg e]
      linarith only [mul_nonneg e (sq_nonneg (x i - x j))]
    · rw [abs_of_nonpos e]
      linarith only [mul_nonpos_of_nonpos_of_nonneg e (sq_nonneg (x i + x j))]
  linarith only [b,bound,eq]

end Moment
end
end N18.Interpolation.Shells
