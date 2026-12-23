import N18.Majority.Pairs

/-!
# Soundness of the large-cut check, before accounting for the reserve
-/
noncomputable section
namespace N18.Majority
open Harmonic (Alloc wv_nn)
open Harmonic.Fast Pair

def pairing (a b : Place → ℝ) := ∑ i, a i*b i

theorem collapsed {n : ℕ} (a : Place → ℝ) {x : Fin n → Place → ℝ} {b : Place → ℝ}
    (h : ∀ i, ∑ k, x k i = b i) : ∑ k, ∑ i, a i*x k i = pairing a b := by
  rw [Finset.sum_comm]
  simp only [pairing,← Finset.mul_sum,h]

theorem first_sum {n : ℕ} (A B : Kernel) (γ : ℝ) (u : Fin n → Place → ℝ)
    (v : Fin (n+1) → Place → ℝ) (x : Fin n → Place → ℝ) (r a : Place → ℝ)
    (h : ∀ i, ∑ k, x k i = a i) :
    ∑ k, ∑ i, (1 + r i + north A B γ u v k i)*x k i =
      (∑ i, a i) + pairing r a + cost (side A γ) u x + cost (first B) v x := by
  have hx : ∑ k, ∑ i, x k i = ∑ i, a i := by rw [Finset.sum_comm];simp only [h]
  simp only [put_north,add_mul,one_mul,Finset.sum_add_distrib, hx,collapsed r h,cost,add_assoc]

theorem second_sum {n : ℕ} (B : Kernel) (u : Fin n → Place → ℝ) (y : Fin (n+1) → Place → ℝ) :
    ∑ l, ∑ i, south B u l i * y l i = cost (last B) u y := by
  simp only [put_south,cost]

theorem upper_total {n : ℕ} {A B : Kernel} {γ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (r : Place → ℝ) {u x : Fin n → Place → ℝ} {v y : Fin (n+1) → Place → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) (hy : ∀ l i, 0 ≤ y l i)
    (hxu : ∀ k i, x k i ≤ u k i) (hyv : ∀ l i, y l i ≤ v l i)
    {m m' a b : Place → ℝ} (hu : ∀ i, ∑ k, u k i = m i) (hv : ∀ i, ∑ l, v l i = m' i)
    (ha : ∀ i, ∑ k, x k i = a i) (hb : ∀ i, ∑ l, y l i = b i) :
    (∑ k, ∑ i, (1 + r i + north A B γ u v k i)*x k i) +
      (∑ l, ∑ i, south B u l i*y l i) ≤
      (∑ i, a i) + pairing r a + outside A m m a a + outside B m m' a b := by
  rw [first_sum _ _ _ _ _ _ _ a ha,second_sum,add_assoc]
  exact add_le_add (add_le_add le_rfl (side_bound hA hg hg' hx hxu hu ha))
    (mixed_bound hB hx hy hxu hyv hu hv ha hb)


theorem augmented_nn (l : Model) {r : ℝ} (hr : 0 ≤ r) (i j : Place) : 0 ≤ augmented l r i j :=
  add_nonneg (coeff_nn _ _ _) (mul_nonneg
    (mul_nonneg (mul_nonneg hr (prob_nn _)) (rho_nn i)) (rho_nn j))

theorem main_pay {l : Model} {δ p t : ℕ} {n : ℕ}
    (h : Volume n) (c : Volume n) (d : Volume (n+1))
    (ht : t ≤ 100) (hp : p ≤ 100)
    (hl : ∀ k i, testLevel l (cells (matN l p)) (cells (matS l)) δ t p h (scan (running c)) (scan (running d)) k i = true)
    {m m' a b : Place → ℝ} {N S : ℝ}
    (ha : Alloc (rates h) (fund c) m a N)
    (hb : Alloc (rates (limits (trans (cells (matS l))) (scan (running c)))) (fund d) m' b S) :
    N + S ≤ (∑ i, a i) + pairing (benefit l (prob δ) (percent p)) a +
      outside (augmented l (percent p)) m m a a + outside (coeff (l.mat true)) m m' a b := by
  obtain ⟨u,x,uc,hx,hxu,hu,xa,nx⟩ := ha
  obtain ⟨v,y,vd,hy,hyv,hv,yb,sy⟩ := hb
  let A := augmented l (percent p)
  let B := coeff (l.mat true)
  have e : cells (matS l) = l.mat true := by simp [matS]
  have hb' (i j) : 0 ≤ B i j := coeff_nn _ _ _
  have hn (k : Fin n) (i : Place) : rates h k i ≤ 1 + benefit l (prob δ) (percent p) i +
      north A B (percent t) u v k i := by
    have w := north_charge l δ t p c d h ht hp k i (hl k i)
    rw [e] at w
    exact w.trans (add_le_add le_rfl (north_mono (coeff_nn _) (coeff_matN _ _)
      hb' (percent_nn t) (percent_le ht) (fun _ _ => wv_nn _) uc vd k i))
  have hs (k : Fin (n+1)) (i : Place) :
      rates (limits (trans (cells (matS l))) (scan (running c))) k i ≤ south B u k i := by
    rw [e]
    exact (south_charge (l.mat true) c k i).trans (south_mono hb' uc k i)
  refine (add_le_add nx sy).trans (le_trans ?_
    (upper_total (augmented_nn l (percent_nn p)) hb' (percent_nn t) (percent_le ht)
      (benefit l (prob δ) (percent p)) hx hy hxu hyv hu hv xa yb))
  exact add_le_add
    (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (hn k i) (hx k i))
    (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (hs k i) (hy k i))


def joint (A : Kernel) (m n : Place → ℝ) : ℝ := ∑ i, ∑ j, A i j * m i * n j

theorem outside_joint (A : Kernel) (m n a b : Place → ℝ) :
    outside A m n a b = joint A a n + joint A m b - joint A a b := by
  simp only [outside,joint,mul_sub,mul_add,← mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem outside_inside (A : Kernel) (m n a b : Place → ℝ) :
    outside A m n a b = joint A m n - joint A (m-a) (n-b) := by
  unfold outside joint
  simp only [← Finset.sum_sub_distrib]
  refine Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ fun j => ?_
  simp only [Pi.sub_apply]
  ring

theorem joint_augmented (l : Model) (r : ℝ) (m n : Place → ℝ) :
    joint (augmented l r) m n =
      joint (coeff (l.mat false)) m n + r*prob l.reserve*pairing rho m*pairing rho n := by
  unfold joint augmented pairing
  simp only [add_mul,Finset.sum_add_distrib]
  apply congrArg (_ + ·)
  rw [mul_assoc (r*prob l.reserve), Finset.sum_mul_sum,Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun j => ?_
  ring

theorem pairing_benefit (l : Model) (δ r : ℝ) (a : Place → ℝ) :
    pairing (benefit l δ r) a = (1-r)*prob l.reserve*(1+δ)*pairing rho a := by
  simp only [pairing,benefit,Finset.mul_sum, mul_assoc]

theorem restore (l : Model) {δ r : ℝ} (hr : r ≤ 1) {m a : Place → ℝ}
    (hm : pairing rho m = 1) (ha : 0 ≤ pairing rho a) (hc : pairing rho a ≤ 1-δ) :
    pairing (benefit l δ r) a + outside (augmented l r) m m a a ≤
      outside (augmented l 1) m m a a := by
  simp only [outside_joint,joint_augmented,hm,pairing_benefit]
  have h := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (prob_nn l.reserve)) ha)
    (sub_nonneg.mpr hc)
  linarith only [h]

def Model.full (l : Model) (s : Bool) : Kernel :=
  if s then coeff (l.mat true) else augmented l 1

end N18.Majority
