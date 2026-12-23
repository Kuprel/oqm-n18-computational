import N18.Radial.ChartDirectNode

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment

/-- A column of feature values, with one coordinate per knot and harmonic. -/
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Rect (n m : ℕ) := Fin n → Fin m → ℝ

variable {n m k : ℕ}

def act (A : Rect n m) (x : V m) : V n := fun i => inner (A i) x

def pull (A : Rect n m) (x : V n) : V m := fun i => ∑ j, A j i * x j

def gram (A : Rect n m) : Rect n n := fun i j => inner (A i) (A j)

def cross (K : Rect n n) (x y : V n) := inner x (act K y)

theorem commute (A : Rect n m) (x : V n) (y : V m) :
    inner x (act A y) = inner y (pull A x) := by
  simp only [act,pull,inner,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dot_sub (x y z : V n) : inner x (y-z) = inner x y - inner x z := by
  simp only [inner,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem sub_dot (x y z : V n) : inner (x-y) z = inner x z - inner y z := by
  simp only [inner,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem symmetry (K : Rect n n) (hs : ∀ i j, K i j = K j i) (x y : V n) :
    cross K x y = cross K y x := by
  have eq : pull K x = act K x := by
    funext i
    unfold pull act inner
    exact Finset.sum_congr rfl fun j _ => congrArg (· * x j) (hs j i)
  rw [cross,commute,eq,cross]

theorem gram_eval (A : Rect n m) (x : V n) :
    cross (gram A) x x = normSq (pull A x) := by
  have m : act (gram A) x = act A (pull A x) := by
    funext i
    refine Eq.trans ?_ (commute A x (A i))
    change inner (gram A i) x = inner x (act A (A i))
    rw [inner_comm]
    have e : gram A i = act A (A i) := by
      funext j
      exact inner_comm (A i) (A j)
    rw [e]
  rw [cross,m,commute]
  simp [inner,normSq,sq]

theorem subtract (K : Rect n n) (hs : ∀ i j, K i j = K j i) (x b : V n) :
    cross K (x-b) (x-b) = cross K x x - 2 * cross K x b + cross K b b := by
  have hx (y : V n) : cross K (x-b) y = cross K x y - cross K b y := sub_dot _ _ _
  rw [hx,symmetry K hs x (x-b),hx,symmetry K hs b (x-b),hx,symmetry K hs b x]
  ring

end Moment
end
end N18.Interpolation.Shells
