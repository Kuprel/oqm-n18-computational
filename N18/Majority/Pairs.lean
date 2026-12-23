import N18.Majority.Payment

/-!
# Bounding what the allocations can pay
For every two levels the assigned coefficients sum to the coefficient
of the ordered pair. The outside mass of either chosen endpoint is at
most the outside mass of the pair. This remains true with fractional cuts.
-/
noncomputable section
namespace N18.Majority
namespace Pair

variable {L T : Type} [Fintype L] [Fintype T]

abbrev Rule (L T : Type) := L → Place → T → Place → ℝ

def over (f : Rule L T) := ∑ i, ∑ j, ∑ k, ∑ l, f k i l j

def flip (f : Rule L T) : Rule T L := fun l j k i => f k i l j

def put (D : Rule L T) (v : T → Place → ℝ) (k : L) (i : Place) :=
  ∑ j, ∑ l, D k i l j * v l j

def cost (D : Rule L T) (v : T → Place → ℝ) (x : L → Place → ℝ) :=
  ∑ k, ∑ i, put D v k i * x k i

theorem over_flip (f : Rule L T) : over (flip f) = over f := by
  unfold over flip
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => Finset.sum_comm

theorem over_add (f g : Rule L T) : over f + over g = over (fun k i l j => f k i l j + g k i l j) := by
  simp only [over,Finset.sum_add_distrib]

theorem over_le {f g : Rule L T} (h : ∀ k i l j, f k i l j ≤ g k i l j) : over f ≤ over g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => h k i l j

theorem cost_eq (D : Rule L T) (v : T → Place → ℝ) (x : L → Place → ℝ) :
    cost D v x = over (fun k i l j => D k i l j * v l j * x k i) := by
  unfold cost put over
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro i
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

def outside (A : Kernel) (m n x y : Place → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (x i*n j + m i*y j - x i*y j)

theorem outside_eq (A : Kernel) (u x : L → Place → ℝ) (v y : T → Place → ℝ)
    {m n a b : Place → ℝ} (hu : ∀ i, ∑ k, u k i = m i) (hv : ∀ i, ∑ l, v l i = n i)
    (hx : ∀ i, ∑ k, x k i = a i) (hy : ∀ i, ∑ l, y l i = b i) :
    outside A m n a b =
      over (fun k i l j => A i j * (x k i*v l j + u k i*y l j - x k i*y l j)) := by
  unfold outside over
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  rw [← hu,← hv,← hx,← hy]
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [← Finset.sum_mul]

theorem local_bound {a b u v x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x ≤ u) (hyv : y ≤ v) :
    a*v*x + b*u*y ≤ (a+b)*(x*v + u*y - x*y) := by
  have h₁ := mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hxu) hy)
  have h₂ := mul_nonneg hb (mul_nonneg hx (sub_nonneg.mpr hyv))
  linarith only [h₁,h₂]

theorem split_bound {D : Rule L T} {E : Rule T L} {A : Kernel}
    (hd : ∀ k i l j, 0 ≤ D k i l j) (he : ∀ l j k i, 0 ≤ E l j k i)
    (hs : ∀ k i l j, D k i l j + E l j k i = A i j)
    {u x : L → Place → ℝ} {v y : T → Place → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) (hy : ∀ l i, 0 ≤ y l i)
    (hxu : ∀ k i, x k i ≤ u k i) (hyv : ∀ l i, y l i ≤ v l i)
    {m n a b : Place → ℝ} (hu : ∀ i, ∑ k, u k i = m i) (hv : ∀ i, ∑ l, v l i = n i)
    (ha : ∀ i, ∑ k, x k i = a i) (hb : ∀ i, ∑ l, y l i = b i) :
    cost D v x + cost E u y ≤ outside A m n a b := by
  rw [outside_eq A u x v y hu hv ha hb,cost_eq,cost_eq]
  conv_lhs => rhs;rw [← over_flip]
  rw [over_add]
  apply over_le
  intro k i l j
  dsimp only [flip]
  rw [← hs k i l j]
  exact local_bound (hd k i l j) (he l j k i) (hx k i) (hy l j) (hxu k i) (hyv l j)


variable {n : ℕ}

def side (A : Kernel) (γ : ℝ) (k : Fin n) (i : Place) (l : Fin n) (j : Place) :=
  (if l.val < k.val+1 then mix A γ i j else 0) + (if l.val < k.val then mix A γ j i else 0)

def first (B : Kernel) (k : Fin n) (i : Place) (l : Fin (n+1)) (j : Place) :=
  if l.val < k.val+1 then B i j else 0

def last (B : Kernel) (l : Fin (n+1)) (j : Place) (k : Fin n) (i : Place) :=
  if k.val < l.val then B i j else 0

theorem put_north (A B : Kernel) (γ : ℝ) (v : Fin n → Place → ℝ) (w : Fin (n+1) → Place → ℝ)
    (k : Fin n) (i : Place) :
    north A B γ v w k i = put (side A γ) v k i + put (first B) w k i := by
  simp only [north,put,side,first,accum,Finset.mul_sum,add_mul,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_add_distrib]

theorem put_south (B : Kernel) (v : Fin n → Place → ℝ) (l : Fin (n+1)) (i : Place) :
    south B v l i = put (last B) v l i := by
  simp only [south,put,last,accum,Finset.mul_sum,mul_ite,ite_mul,mul_zero,zero_mul]

theorem discount (A : Kernel) (m x : Place → ℝ) :
    outside (fun i j => A i j + A j i) m m x x =
      outside A m m x x + outside A m m x x := by
  simp only [outside,add_mul,Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  ring

theorem side_bound {A : Kernel} {γ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {v x : Fin n → Place → ℝ} (hx : ∀ k i, 0 ≤ x k i) (hxv : ∀ k i, x k i ≤ v k i)
    {m a : Place → ℝ} (hv : ∀ i, ∑ k, v k i = m i) (ha : ∀ i, ∑ k, x k i = a i) :
    cost (side A γ) v x ≤ outside A m m a a := by
  have hn (k : Fin n) i (l : Fin n) j : 0 ≤ side A γ k i l j := by
    unfold side
    exact add_nonneg (by split;exact mix_nn hA hg hg' _ _;exact le_rfl)
      (by split;exact mix_nn hA hg hg' _ _;exact le_rfl)
  have hs (k : Fin n) i (l : Fin n) j :
      side A γ k i l j + side A γ l j k i = A i j + A j i := by
    unfold side mix
    split_ifs <;> first | omega | ring
  have h := split_bound (A := fun i j => A i j + A j i) hn hn hs hx hx hxv hxv hv hv ha ha
  rw [discount] at h
  linarith only [h]

theorem mixed_bound {B : Kernel} (hB : ∀ i j, 0 ≤ B i j)
    {u x : Fin n → Place → ℝ} {v y : Fin (n+1) → Place → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) (hy : ∀ l i, 0 ≤ y l i)
    (hxu : ∀ k i, x k i ≤ u k i) (hyv : ∀ l i, y l i ≤ v l i)
    {m m' a b : Place → ℝ} (hu : ∀ i, ∑ k, u k i = m i) (hv : ∀ i, ∑ l, v l i = m' i)
    (ha : ∀ i, ∑ k, x k i = a i) (hb : ∀ i, ∑ l, y l i = b i) :
    cost (first B) v x + cost (last B) u y ≤ outside B m m' a b := by
  refine split_bound ?_ ?_ ?_ hx hy hxu hyv hu hv ha hb
  · intro k i l j
    unfold first
    split;exact hB _ _;exact le_rfl
  · intro l j k i
    unfold last
    split;exact hB _ _;exact le_rfl
  · intro k i l j
    unfold first last
    split_ifs <;> first | omega | ring

end Pair
end N18.Majority
