import N18.Harmonic.Pairs

/-!
# Soundness of the large-cut check, before accounting for the reserve
-/
noncomputable section
namespace N18.Harmonic
open Fast Pair

def pairing (a b : Ix → ℝ) := ∑ i, a i*b i

theorem collapsed {n : ℕ} (a : Ix → ℝ) {x : Fin n → Ix → ℝ} {b : Ix → ℝ}
    (h : ∀ i, ∑ k, x k i = b i) : ∑ k, ∑ i, a i*x k i = pairing a b := by
  rw [Finset.sum_comm]
  simp only [pairing,← Finset.mul_sum,h]

theorem first_sum {n : ℕ} (A B : Matrix) (γ : ℝ) (u : Fin n → Ix → ℝ)
    (v : Fin (n+1) → Ix → ℝ) (x : Fin n → Ix → ℝ) (r a : Ix → ℝ)
    (h : ∀ i, ∑ k, x k i = a i) :
    ∑ k, ∑ i, (1 + r i + north A B γ u v k i)*x k i =
      (∑ i, a i) + pairing r a + cost (side A γ) u x + cost (first B) v x := by
  have hx : ∑ k, ∑ i, x k i = ∑ i, a i := by rw [Finset.sum_comm];simp only [h]
  simp only [put_north,add_mul,one_mul,Finset.sum_add_distrib, hx,collapsed r h,cost,add_assoc]

theorem second_sum {n : ℕ} (B : Matrix) (u : Fin n → Ix → ℝ) (y : Fin (n+1) → Ix → ℝ) :
    ∑ l, ∑ i, south B u l i * y l i = cost (last B) u y := by
  simp only [put_south,cost]

theorem upper_total {n : ℕ} {A B : Matrix} {γ : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (r : Ix → ℝ) {u x : Fin n → Ix → ℝ} {v y : Fin (n+1) → Ix → ℝ}
    (hx : ∀ k i, 0 ≤ x k i) (hy : ∀ l i, 0 ≤ y l i)
    (hxu : ∀ k i, x k i ≤ u k i) (hyv : ∀ l i, y l i ≤ v l i)
    {m a b : Ix → ℝ} (hu : ∀ i, ∑ k, u k i = m i) (hv : ∀ i, ∑ l, v l i = m i)
    (ha : ∀ i, ∑ k, x k i = a i) (hb : ∀ i, ∑ l, y l i = b i) :
    (∑ k, ∑ i, (1 + r i + north A B γ u v k i)*x k i) +
      (∑ l, ∑ i, south B u l i*y l i) ≤
      (∑ i, a i) + pairing r a + outside A m m a a + outside B m m a b := by
  rw [first_sum _ _ _ _ _ _ _ a ha,second_sum,add_assoc]
  exact add_le_add (add_le_add le_rfl (side_bound hA hg hg' hx hxu hu ha))
    (mixed_bound hB hx hy hxu hyv hu hv ha hb)


theorem augmented_nn (l : Law) {r : ℝ} (hr : 0 ≤ r) (i j : Ix) : 0 ≤ augmented l r i j :=
  add_nonneg (coeff_nn _ _ _) (mul_nonneg
    (mul_nonneg (mul_nonneg hr (prob_nn _)) (rho_nn i)) (rho_nn j))

theorem main_pay {l : Law} {δ p t : ℕ} {n : ℕ}
    (h : Book n) (c : Book n) (d : Book (n+1))
    (ht : t ≤ 100) (hp : p ≤ 100)
    (hl : ∀ k i, testLevel l (matN l p) (matS l) δ t p h (running c) (running d) k i = true)
    {m a b : Ix → ℝ} {N S : ℝ}
    (ha : Alloc (rates h) (fund c) m a N)
    (hb : Alloc (rates (limits (trans (matS l)) (running c))) (fund d) m b S) :
    N + S ≤ (∑ i, a i) + pairing (benefit l (prob δ) (percent p)) a +
      outside (augmented l (percent p)) m m a a + outside (coeff (l.mat true)) m m a b := by
  obtain ⟨u,x,uc,hx,hxu,hu,xa,nx⟩ := ha
  obtain ⟨v,y,vd,hy,hyv,hv,yb,sy⟩ := hb
  let A := augmented l (percent p)
  let B := coeff (l.mat true)
  have e : matS l = l.mat true := by simp [matS]
  have hb' (i j) : 0 ≤ B i j := coeff_nn _ _ _
  have hn (k : Fin n) (i : Ix) : rates h k i ≤ 1 + benefit l (prob δ) (percent p) i +
      north A B (percent t) u v k i := by
    have w := north_charge l δ t p c d h ht hp k i (hl k i)
    rw [e] at w
    exact w.trans (add_le_add le_rfl (north_mono (coeff_nn _) (coeff_matN _ _)
      hb' (percent_nn t) (percent_le ht) (fun _ _ => wv_nn _) uc vd k i))
  have hs (k : Fin (n+1)) (i : Ix) :
      rates (limits (trans (matS l)) (running c)) k i ≤ south B u k i := by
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

theorem levels_pay {g : Grid} {l : Law} {t : Tilt} {δ : ℕ} (h : Heights)
    (hg : Safe g l t) {x y : Lat → Ray → ℝ} (hx : Good g x) (hy : Good g y)
    (hok : high l g δ t h = true) :
    expect g (fun z r => (price false (beam l t z) r.X + shift false)*x z r) +
      expect g (fun z r => (price true (beam l t z) r.X + shift true)*y z r) ≤
      (∑ i, moment g x i) + pairing (benefit l (prob δ) (percent h.portion)) (moment g x) +
      outside (augmented l (percent h.portion)) (mean g) (mean g) (moment g x) (moment g x) +
      outside (coeff (l.mat true)) (mean g) (mean g) (moment g x) (moment g y) := by
  let ps := g.lon.map point
  let a := paid ps (g.lat.map (slice false l t)) h.data
  let u := limits (trans (matS l)) (running a.book)
  let b := paid ps (g.lat.map (slice true l t)) u
  simp only [high,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨ht,hp⟩,ha⟩,hb⟩,hc⟩ := hok
  exact main_pay h.data a.book b.book ht hp
    (fun k i => indices_all (List.all_eq_true.mp hc k (List.mem_finRange k)) i)
    (book_alloc hg _ false hx ha) (book_alloc hg u true hy hb)

end N18.Harmonic
