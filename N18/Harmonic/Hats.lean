import N18.Harmonic.Tally

/-!
# Lifting the angular bins to latitude features
The two contributions are multiplied by the nonnegative coordinates of
the adjacent knots. Each of these multiplications and the quadrature
weight is rounded down by the verifier.
-/
noncomputable section
namespace N18.Harmonic
open Fast

def Lat.l (z : Lat) : ℝ := (z.left:ℝ) / z.span
def Lat.r (z : Lat) : ℝ := (z.right:ℝ) / z.span
def Lat.hat (z : Lat) (k : K) : ℝ :=
  (if k = z.j.castSucc then z.l else 0) + (if k = z.j.succ then z.r else 0)
def Lat.weight (z : Lat) : ℝ := (z.w:ℝ)/(2*U)

theorem Lat.l_nn (z : Lat) : 0 ≤ z.l := by unfold l; positivity
theorem Lat.r_nn (z : Lat) : 0 ≤ z.r := by unfold r; positivity
theorem Lat.hat_nn (z : Lat) (k : K) : 0 ≤ z.hat k := by
  unfold hat
  exact add_nonneg (by split;exact z.l_nn;exact le_rfl) (by split;exact z.r_nn;exact le_rfl)
theorem Lat.weight_nn (z : Lat) : 0 ≤ z.weight := by unfold weight; positivity

theorem Lat.hat_eval (z : Lat) (f : K → ℝ) :
    ∑ k, f k * z.hat k = f z.j.castSucc*z.l + f z.j.succ*z.r := by
  simp [hat,mul_add,mul_ite,Finset.sum_add_distrib]

theorem part_le (a b : ℕ) : wh (a*H/b).toUInt64 ≤ (a:ℝ)/b := by
  rcases Nat.eq_zero_or_pos b with (rfl|hb)
  · simp
  refine (wh_scale _).trans ((div_le_div_of_nonneg_right (floor_bound _ hb) h_pos.le).trans_eq ?_)
  rw [Nat.cast_mul,div_right_comm,mul_div_cancel_right₀ _ h_pos.ne']

theorem weight_le (z : Lat) : wv (z.w*50000).toUInt64 ≤ z.weight := by
  refine (wv_scale _).trans_eq ?_
  rw [Lat.weight,Nat.cast_mul,v_val,u_val]
  push_cast
  ring

variable {n : ℕ}

def rates (a : Book n) (k : Fin n) (i : Ix) := wh (((a.get i.1).get k).get i.2)
def fund (a : Book n) (k : Fin n) (i : Ix) := wv (((a.get i.1).get k).get i.2)

theorem blend_le (a : Book n) (z : Lat) (k : Fin n) (s : SignPair) :
    rate (blend (a.get z.j.castSucc) (a.get z.j.succ)
      (z.left*H/z.span).toUInt64 (z.right*H/z.span).toUInt64) k s ≤
        ∑ j, rates a k (j,s) * z.hat j := by
  rw [z.hat_eval]
  simp only [rate,blend,rates,vget, Vector.getElem_zipWith,get_four]
  exact (wh_add ..).trans <| add_le_add
    ((wh_mul ..).trans (mul_le_mul_of_nonneg_left (part_le ..) (wh_nn _)))
    ((wh_mul ..).trans (mul_le_mul_of_nonneg_left (part_le ..) (wh_nn _)))

theorem alloc_hat {h lo : Fin n → SignPair → ℝ} {m g : SignPair → ℝ} {b : ℝ}
    (a : Alloc h lo m g b) (z : Lat) (u : Fin n → Ix → ℝ)
    (hu : ∀ k s, h k s ≤ ∑ j, u k (j,s) * z.hat j) :
    Alloc u (fun k i => lo k i.2*z.hat i.1)
      (fun i => m i.2*z.hat i.1) (fun i => g i.2*z.hat i.1) b := by
  obtain ⟨v,w,l,p,q,t,r,e⟩ := a
  refine ⟨fun k i => v k i.2*z.hat i.1,fun k i => w k i.2*z.hat i.1,
    fun k i => mul_le_mul_of_nonneg_right (l k i.2) (z.hat_nn _),
    fun k i => mul_nonneg (p k i.2) (z.hat_nn _),
    fun k i => mul_le_mul_of_nonneg_right (q k i.2) (z.hat_nn _),?_,?_,e.trans ?_⟩
  · simp only [← Finset.sum_mul,t,implies_true]
  · simp only [← Finset.sum_mul,r,implies_true]
  · apply Finset.sum_le_sum
    intro k _
    conv_rhs => rw [Fintype.sum_prod_type,Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => (mul_le_mul_of_nonneg_right (hu k s) (p k s)).trans_eq ?_
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intros
    ring


theorem post_le (a : Book n) (i : K) (v : Line n) {p : ℕ} (hp : 0 < p) (hp' : p < 2^64)
    (part mass : W) {x y : ℝ} (hx : wh part ≤ x) (hy : wv mass ≤ y)
    (k : Fin n) (j : Ix) :
    fund (post a i v p.toUInt64 part mass) k j ≤ fund a k j +
      (if j.1 = i then rate v k j.2 * x * (y/p) else 0) := by
  rcases j with ⟨j,s⟩
  simp only [fund,post,vget,Vector.getElem_set]
  by_cases e : j = i
  · subst j
    simp only [↓reduceIte,credit,Vector.getElem_zipWith,get_four]
    refine (wv_add _ _).trans (add_le_add le_rfl ((wv_mul ..).trans ?_))
    have l := wh_div ((v.get k).get s) hp hp'
    have h₁ : wh (times ((v.get k).get s / p.toUInt64) part) ≤ rate v k s / p * x :=
      (wh_mul ..).trans (mul_le_mul l hx (wh_nn _) ((wh_nn _).trans l))
    refine (mul_le_mul h₁ hy (wv_nn _) ((wh_nn _).trans h₁)).trans_eq ?_
    ring
  · rw [if_neg (show i.val ≠ j.val from fun h => e (Fin.ext h.symm)),if_neg e,add_zero]

theorem posts_le (a : Book n) (z : Lat) (v : Line n) {p : ℕ} (hp : 0 < p) (hp' : p < 2^64)
    (k : Fin n) (j : Ix) :
    let u := post a z.j.castSucc v p.toUInt64 (z.left*H/z.span).toUInt64 (z.w*50000).toUInt64
    let b := post u z.j.succ v p.toUInt64 (z.right*H/z.span).toUInt64 (z.w*50000).toUInt64
    fund b k j ≤ fund a k j + rate v k j.2 * z.hat j.1 * (z.weight/p) := by
  refine (post_le _ _ _ hp hp' _ _ (part_le ..) (weight_le z) k j).trans
    ((add_le_add (post_le _ _ _ hp hp' _ _ (part_le ..) (weight_le z) k j)
      (le_refl _)).trans_eq ?_)
  simp only [Lat.hat,Lat.l,Lat.r,mul_add,add_mul,mul_ite,ite_mul,mul_zero,zero_mul,add_assoc]

end N18.Harmonic
