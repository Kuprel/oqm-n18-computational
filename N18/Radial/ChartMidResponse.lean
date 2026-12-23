import N18.Radial.ChartMidPack
import N18.Radial.ChartMomentCover

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k m : ℕ}

def product (U : Rect n m) (Y : Rect m k) : Rect n k :=
  fun i j => ∑ h, U i h * Y h j

theorem product_act (U : Rect n m) (Y : Rect m k) (x : V k) :
    act (product U Y) x = act U (act Y x) := by
  funext i
  simp only [act,product,inner,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j _ => by ring

theorem plus_act (U Y : Rect n k) (x : V k) :
    act (fun i j => U i j + Y i j) x = act U x + act Y x := by
  funext i
  simp only [act,inner,add_mul,Finset.sum_add_distrib,Pi.add_apply]

theorem action (p : V n) (U : Rect n k) (x : V k) (i : Fin n) :
    act (fun j => head (p j) (U j)) (head 1 x) i = p i + act U x i := by
  unfold act
  rw [head_dot]
  simp [head,tail,inner]

namespace Split
variable (F : Split n k m)

def response (a : ℝ) (Y : Rect m (k+1)) : Rect n (k+1) := fun i j =>
  head 0 (fun h => a*F.U i h) j + product F.D Y i j

theorem response_act (a : ℝ) (Y : Rect m (k+1)) (u : V k) :
    act (F.response a Y) (head 1 u) = F.direction a u (act Y (head 1 u)) := by
  unfold response
  rw [plus_act (fun i => head 0 (fun h => a*F.U i h)) (product F.D Y),
    product_act]
  funext i
  rw [Pi.add_apply,action (fun _ => 0) (fun i h => a*F.U i h),zero_add,direction]
  simp only [act,inner,Finset.mul_sum,mul_assoc]

end Split

end Moment
end
end N18.Interpolation.Shells
