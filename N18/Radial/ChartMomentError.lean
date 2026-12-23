import N18.Radial.ChartMomentAlgebra

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k m : ℕ}

def l1 (x : V n) := ∑ i, |x i|

theorem triangle (x y : V n) : l1 (x-y) ≤ l1 x + l1 y := by
  rw [l1,l1,l1,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub _ _

theorem dominated {K H : Rect n n} {ε : ℝ} (e : ∀ i j, |K i j - H i j| ≤ ε)
    (x y : V n) : cross K x y - cross H x y ≤ ε * l1 x * l1 y := by
  rw [l1,l1,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  simp only [cross,act,inner,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    _ = (K i j - H i j)*x i*y j := by ring
    _ ≤ |(K i j - H i j)*x i*y j| := le_abs_self _
    _ = |K i j - H i j| * |x i| * |y j| := by rw [abs_mul,abs_mul]
    _ ≤ ε * |x i| * |y j| := by gcongr; exact e i j
    _ = _ := by ring

def model (U : Rect n k) (D : Rect n m) (q l : V n) : Rect n n :=
  fun i j => gram U i j - gram D i j + q i * l j + l i * q j

theorem cross_model (U : Rect n k) (D : Rect n m) (q l x : V n) :
    cross (model U D q l) x x =
    normSq (pull U x) - normSq (pull D x) + 2 * inner q x * inner l x := by
  rw [← gram_eval,← gram_eval]
  have eq (i : Fin n) :
      act (model U D q l) x i = act (gram U) x i - act (gram D) x i +
        q i * inner l x + l i * inner q x := by
    simp only [act,model,inner,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp only [cross,inner,eq,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have e (a : V n) (z : ℝ) : (∑ i, x i * (a i*z)) = (∑ i, a i * x i)*z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e,e]
  ring

end Moment
end
end N18.Interpolation.Shells
