import N18.Radial.ChartMidImage

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n m : ℕ}

def head (a : ℝ) (x : V n) : V (n+1) := Fin.cons a x
def tail (x : V (n+1)) : V n := fun i => x i.succ

theorem head_dot (a : ℝ) (x : V n) (p : V (n+1)) :
    inner p (head a x) = p 0 * a + inner (tail p) x := by
  rw [inner,Fin.sum_univ_succ]
  simp [inner,head,tail]

theorem cross_sum (K J : Rect n m) (x : V n) (y : V m) :
    inner x (act (fun i j => K i j + J i j) y) = inner x (act K y) + inner x (act J y) := by
  simp only [inner,act,add_mul,mul_add,Finset.sum_add_distrib]

theorem cross_sub (K J : Rect n n) (x y : V n) :
    cross (fun i j => K i j - J i j) x y = cross K x y - cross J x y := by
  simp only [cross,inner,act,sub_mul,mul_sub,Finset.sum_sub_distrib]

theorem cross_diagonal (a : V n) (x : V n) :
    cross (fun i j => if i = j then a i else 0) x x = ∑ i, a i * x i ^ 2 := by
  simp only [cross,inner,act,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cross_rank (u : V n) (d : ℝ) (x : V n) :
    cross (fun i j => u i * u j / d) x x = (inner u x)^2 / d := by
  simp only [cross,inner,act,sq,Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem cross_head (A : Rect (n+1) (n+1)) (x : V (n+1)) :
    cross A x x =
      A 0 0 * x 0 ^ 2 + x 0 * inner (fun i => A 0 i.succ + A i.succ 0) (tail x) +
      cross (fun i j => A i.succ j.succ) (tail x) (tail x) := by
  rw [cross,inner,Fin.sum_univ_succ]
  simp only [act,inner,Fin.sum_univ_succ (n:=n),mul_add,add_mul,tail,cross,
    Finset.sum_add_distrib]
  have e : (∑ i : Fin n, x i.succ * (A i.succ 0 * x 0)) =
      x 0 * ∑ i : Fin n, A i.succ 0 * x i.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

end Moment
end
end N18.Interpolation.Shells
