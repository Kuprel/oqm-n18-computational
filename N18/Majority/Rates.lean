import N18.Majority.Packets
import N18.Harmonic.Demand

/-!
# Lifting the angular bins to latitude features
The two contributions are multiplied by the nonnegative coordinates of
the adjacent knots. Each of these multiplications and the quadrature
weight is rounded down by the verifier.
-/
noncomputable section
namespace N18.Majority
open Harmonic (SignPair W H V U M wh wv Alloc rate vget get_four wh_scale wv_scale floor_bound h_pos v_pos u_val h_val v_val wh_add wh_mul wh_nn wv_add wv_mul wv_nn wh_div part_le)
open Harmonic.Fast

def Hat.u (z : Hat) : ℝ := (z.l:ℝ) / z.span
def Hat.v (z : Hat) : ℝ := (z.r:ℝ) / z.span
def Hat.hat (z : Hat) (k : Pos) : ℝ :=
  (if k = z.j.castSucc then z.u else 0) + (if k = z.j.succ then z.v else 0)
def Hat.weight (z : Hat) : ℝ := (z.w:ℝ)/(6*U)

theorem Hat.l_nn (z : Hat) : 0 ≤ z.u := by unfold u; positivity
theorem Hat.r_nn (z : Hat) : 0 ≤ z.v := by unfold v; positivity
theorem Hat.hat_nn (z : Hat) (k : Pos) : 0 ≤ z.hat k := by
  unfold hat
  exact add_nonneg (by split;exact z.l_nn;exact le_rfl) (by split;exact z.r_nn;exact le_rfl)
theorem Hat.weight_nn (z : Hat) : 0 ≤ z.weight := by unfold weight; positivity

theorem Hat.hat_eval (z : Hat) (f : Pos → ℝ) :
    ∑ k, f k * z.hat k = f z.j.castSucc*z.u + f z.j.succ*z.v := by
  simp [hat,mul_add,mul_ite,Finset.sum_add_distrib]

theorem weight_le (z : Hat) : wv z.mass ≤ z.weight := by
  refine (wv_scale _).trans ((div_le_div_of_nonneg_right (floor_bound _ (by decide)) v_pos.le).trans_eq ?_)
  unfold Hat.weight
  push_cast
  rw [v_val,u_val]
  ring

variable {n : ℕ}

def rates (a : Volume n) (k : Fin n) (i : Place) := wh (((a.get i.1).get k).get i.2)
def fund (a : Volume n) (k : Fin n) (i : Place) := wv (((a.get i.1).get k).get i.2)

theorem blend_le (a : Volume n) (z : Hat) (k : Fin n) (s : SignPair) :
    rate (blend (a.get z.j.castSucc) (a.get z.j.succ)
      (z.l*H/z.span).toUInt64 (z.r*H/z.span).toUInt64) k s ≤
        ∑ j, rates a k (j,s) * z.hat j := by
  rw [z.hat_eval]
  simp only [rate,blend,rates,vget, Vector.getElem_zipWith,get_four]
  exact (wh_add ..).trans <| add_le_add
    ((wh_mul ..).trans (mul_le_mul_of_nonneg_left (part_le ..) (wh_nn _)))
    ((wh_mul ..).trans (mul_le_mul_of_nonneg_left (part_le ..) (wh_nn _)))

theorem alloc_hat {h lo : Fin n → SignPair → ℝ} {m g : SignPair → ℝ} {b : ℝ}
    (a : Alloc h lo m g b) (z : Hat) (u : Fin n → Place → ℝ)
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


theorem post_le (a : Volume n) (i : Pos) (v : Line n) {p : ℕ} (hp : 0 < p) (hp' : p < 2^64)
    (part mass : W) {x y : ℝ} (hx : wh part ≤ x) (hy : wv mass ≤ y)
    (k : Fin n) (j : Place) :
    fund (postCost a i v p.toUInt64 part mass) k j ≤ fund a k j +
      (if j.1 = i then rate v k j.2 * x * (y/p) else 0) := by
  rcases j with ⟨j,s⟩
  simp only [fund,postCost,vget,Vector.getElem_set]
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

theorem posts_le (a : Volume n) (z : Hat) (v : Line n) {p : ℕ} (hp : 0 < p) (hp' : p < 2^64)
    (k : Fin n) (j : Place) :
    let u := postCost a z.j.castSucc v p.toUInt64 (z.l*H/z.span).toUInt64 z.mass
    let b := postCost u z.j.succ v p.toUInt64 (z.r*H/z.span).toUInt64 z.mass
    fund b k j ≤ fund a k j + rate v k j.2 * z.hat j.1 * (z.weight/p) := by
  refine (post_le _ _ _ hp hp' _ _ (part_le ..) (weight_le z) k j).trans
    ((add_le_add (post_le _ _ _ hp hp' _ _ (part_le ..) (weight_le z) k j)
      (le_refl _)).trans_eq ?_)
  simp only [Hat.hat,Hat.u,Hat.v,mul_add,add_mul,mul_ite,ite_mul,mul_zero,zero_mul,add_assoc]

end N18.Majority
