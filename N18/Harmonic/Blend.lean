import N18.Harmonic.Balance

/-!
# Interpolation weights and their elementary inequalities
-/
noncomputable section
namespace N18.Harmonic

structure Mix where
  a : ℝ
  b : ℝ
  left : 0 ≤ a
  right : 0 ≤ b
  unit : a+b = 1

namespace Mix

def avg (u : Mix) (x y : ℝ) := u.a*x + u.b*y

theorem get {a x b : ℝ} (h : a ≤ x) (h' : x ≤ b) :
    ∃ u : Mix, u.avg a b = x := by
  rcases eq_or_lt_of_le (h.trans h') with e|e
  · exact ⟨⟨1,0,by norm_num,le_rfl,by norm_num⟩,by unfold avg;dsimp;linarith⟩
  have hd := sub_pos.mpr e
  refine ⟨⟨(b-x)/(b-a),(x-a)/(b-a),div_nonneg (sub_nonneg.mpr h') hd.le,
    div_nonneg (sub_nonneg.mpr h) hd.le,?_⟩,?_⟩
  · field_simp
    ring
  · unfold avg
    dsimp
    field_simp
    ring

variable (u : Mix)
variable {x y v w : ℝ}

@[simp] theorem same (x : ℝ) : u.avg x x = x := by
  unfold avg
  rw [← add_mul,u.unit,one_mul]

theorem mono (h : x ≤ v) (k : y ≤ w) : u.avg x y ≤ u.avg v w :=
  add_le_add (mul_le_mul_of_nonneg_left h u.left) (mul_le_mul_of_nonneg_left k u.right)

theorem upper (h : x ≤ v) (k : y ≤ v) : u.avg x y ≤ v :=
  (u.mono h k).trans_eq (u.same _)

theorem lower (h : v ≤ x) (k : v ≤ y) : v ≤ u.avg x y :=
  (u.same _).symm.le.trans (u.mono h k)

theorem add (x y v w : ℝ) : u.avg (x+y) (v+w) = u.avg x v + u.avg y w := by
  unfold avg; ring

theorem sub (x y v w : ℝ) : u.avg (x-y) (v-w) = u.avg x v - u.avg y w := by
  unfold avg; ring

theorem mul (x y r : ℝ) : u.avg (x*r) (y*r) = u.avg x y*r := by unfold avg;ring

theorem const_mul (r x y : ℝ) : u.avg (r*x) (r*y) = r*u.avg x y := by unfold avg;ring

theorem swap (w : Mix) (x y v z : ℝ) :
    u.avg (w.avg x y) (w.avg v z) = w.avg (u.avg x v) (u.avg y z) := by
  unfold avg;ring

theorem sum {ι : Type} [Fintype ι] (f g : ι → ℝ) :
    u.avg (∑ i, f i) (∑ i, g i) = ∑ i, u.avg (f i) (g i) := by
  simp only [avg,Finset.mul_sum,Finset.sum_add_distrib]

theorem clip (x y v w : ℝ) : max (u.avg x v) (u.avg y w) ≤ u.avg (max x y) (max v w) :=
  max_le (u.mono (le_max_left ..) (le_max_left ..)) (u.mono (le_max_right ..) (le_max_right ..))

theorem abs_le (x y : ℝ) : |u.avg x y| ≤ u.avg |x| |y| := by
  unfold avg
  simpa only [abs_mul,abs_of_nonneg u.left,abs_of_nonneg u.right] using
    abs_add_le (u.a*x) (u.b*y)

theorem square (x y : ℝ) : (u.avg x y)^2 ≤ u.avg (x^2) (y^2) := by
  unfold avg
  linarith only [mul_nonneg (mul_nonneg u.left u.right) (sq_nonneg (x-y)),
    congrArg (· * (u.a*x^2 + u.b*y^2)) u.unit]

theorem disk {d : ℝ} (h : x^2+y^2 ≤ d) (k : v^2+w^2 ≤ d) :
    (u.avg x v)^2+(u.avg y w)^2 ≤ d :=
  (add_le_add (u.square ..) (u.square ..)).trans ((u.add ..).symm.le.trans (u.upper h k))

theorem fill {r : ℝ} (h : x ≤ y) (k : v ≤ w) (e : u.avg x v ≤ r) (f : r ≤ u.avg y w) :
    ∃ p q, x ≤ p ∧ p ≤ y ∧ v ≤ q ∧ q ≤ w ∧ u.avg p q = r := by
  obtain ⟨z,e⟩ := get e f
  exact ⟨z.avg x y,z.avg v w,z.lower le_rfl h,z.upper h le_rfl,z.lower le_rfl k,
    z.upper k le_rfl,(u.swap ..).trans e⟩

theorem crossing (x y : ℝ) (hx : x ≤ 0) (hy : 0 ≤ y) :
    ∃ u : Mix, u.avg x y = 0 := get hx hy
end Mix

def quoteAt (s : Bool) (b x : ℝ) := max b |x| + sg s * b

theorem quote_mixed (s : Bool) (u : Mix) (b x a y : ℝ) :
    quoteAt s (u.avg b a) (u.avg x y) ≤ u.avg (quoteAt s b x) (quoteAt s a y) := by
  unfold quoteAt
  rw [u.add,u.const_mul]
  exact add_le_add_left ((max_le_max le_rfl (u.abs_le ..)).trans (u.clip ..)) _

#print axioms Mix.fill
end N18.Harmonic
