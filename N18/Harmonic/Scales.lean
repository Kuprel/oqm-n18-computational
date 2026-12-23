import N18.Harmonic.Arithmetic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

noncomputable section
namespace N18.Harmonic
open Fast

@[simp] theorem h_val : (H : ℝ) = 1000000000000 := by norm_num [H]
@[simp] theorem m_val : (M : ℝ) = 1000000 := by norm_num [M]
@[simp] theorem u_val : (U : ℝ) = 10000000000 := by norm_num [U]
@[simp] theorem v_val : (V : ℝ) = 1000000000000000 := by norm_num [V]
@[simp] theorem q_val : (Q : ℝ) = 275 := by norm_num [Q]

theorem h_pos : (0 : ℝ) < H := by rw [h_val]; norm_num
theorem m_pos : (0 : ℝ) < M := by rw [m_val]; norm_num
theorem u_pos : (0 : ℝ) < U := by rw [u_val]; norm_num
theorem v_pos : (0 : ℝ) < V := by rw [v_val]; norm_num
theorem q_pos : (0 : ℝ) < Q := by rw [q_val]; norm_num

def wh (a : W) : ℝ := a.toNat / (H : ℝ)
def wv (a : W) : ℝ := a.toNat / (V : ℝ)

theorem wh_nn (a : W) : 0 ≤ wh a := div_nonneg (by positivity) h_pos.le
theorem wv_nn (a : W) : 0 ≤ wv a := div_nonneg (by positivity) v_pos.le
@[simp] theorem wh_zero : wh 0 = 0 := by simp [wh]
@[simp] theorem wv_zero : wv 0 = 0 := by simp [wv]
@[simp] theorem wh_d : wh d = 1 := by rw [wh,d_nat,div_self h_pos.ne']
theorem wh_mono {a b : W} (h : a ≤ b) : wh a ≤ wh b := by
  rw [UInt64.le_iff_toNat_le] at h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) h_pos.le
theorem wh_add (a b : W) : wh (a+b) ≤ wh a + wh b := by
  unfold wh
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Fast.add_le a b) h_pos.le
theorem wv_add (a b : W) : wv (a+b) ≤ wv a + wv b := by
  unfold wv
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Fast.add_le a b) v_pos.le
theorem wh_sub {a b : W} (h : b ≤ a) : wh (a-b) = wh a - wh b := by
  unfold wh
  rw [UInt64.toNat_sub_of_le _ _ h,Nat.cast_sub (UInt64.le_iff_toNat_le.mp h),sub_div]
theorem wh_mul (a b : W) : wh (times a b) ≤ wh a * wh b := by
  unfold wh
  rw [div_mul_div_comm,div_mul_eq_div_div, div_le_div_iff_of_pos_right h_pos]
  exact (le_div_iff₀ h_pos).mpr (by exact_mod_cast times_le a b)
theorem wv_mul (a b : W) : wv (times a b) ≤ wh a * wv b := by
  unfold wh wv
  rw [div_mul_div_comm,div_mul_eq_div_div, div_le_div_iff_of_pos_right v_pos]
  exact (le_div_iff₀ h_pos).mpr (by exact_mod_cast times_le a b)

theorem floor_bound (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a/b : ℕ) : ℝ) ≤ (a:ℝ)/b := by
  exact (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr
    (by exact_mod_cast Nat.div_mul_le_self a b)

theorem wh_div (a : W) {b : ℕ} (hb : 0 < b) (h : b < 2^64) :
    wh (a/b.toUInt64) ≤ wh a / b := by
  unfold wh
  rw [UInt64.toNat_div, word_eq h,div_right_comm (a.toNat:ℝ)]
  exact div_le_div_of_nonneg_right (floor_bound _ hb) h_pos.le

theorem wh_ratio (a b : W) : wh (ratio a b) * wh b ≤ wh a := by
  unfold wh
  rw [div_mul_div_comm,div_mul_eq_div_div, div_le_div_iff_of_pos_right h_pos]
  exact (div_le_iff₀ h_pos).mpr (by exact_mod_cast ratio_le a b)

theorem wh_scale (a : ℕ) : wh a.toUInt64 ≤ (a:ℝ)/H :=
  div_le_div_of_nonneg_right (by exact_mod_cast word_le a) h_pos.le
theorem wv_scale (a : ℕ) : wv a.toUInt64 ≤ (a:ℝ)/V :=
  div_le_div_of_nonneg_right (by exact_mod_cast word_le a) v_pos.le

@[simp] theorem get_four (f : SignPair → W) (i : SignPair) : (four f).get i = f i := by
  rcases i with ⟨(_|_),(_|_)⟩ <;> rfl

theorem sum_four (f : SignPair → ℝ) :
    ∑ i, f i = f (false,false)+f (true,false)+f (false,true)+f (true,true) := by
  simp only [SignPair, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem eval_bound (a b : Four) : wh (a.eval b) ≤ ∑ s, wh (a.get s) * wh (b.get s) := by
  rw [sum_four]
  exact (wh_add _ _).trans (_root_.add_le_add ((wh_add _ _).trans
    (_root_.add_le_add ((wh_add _ _).trans (_root_.add_le_add (wh_mul ..) (wh_mul ..)))
      (wh_mul ..))) (wh_mul ..))

theorem choose_bound {n : ℕ} (a : Line (n+1)) (p : Point) (x : W) (k : ℕ)
    (hok : (chooseLevel a p x k).ok = true) :
    let s := chooseLevel a p x k
    s.w ≤ d ∧ wh x ≤ wh s.w * wh ((a.get s.i).eval p.f) +
      (1-wh s.w) * wh ((a.get s.j).eval p.f) := by
  unfold chooseLevel at hok ⊢
  dsimp only at hok ⊢
  split at hok <;> rename_i hj
  · rw [dif_pos hj]
    split at hok <;> rename_i hlo
    · rw [if_pos hlo]
      let lo := a[(locate a p x (n+1) k)-1].eval p.f
      let hi := a[locate a p x (n+1) k].eval p.f
      have hx : x ≤ hi := of_decide_eq_true hok
      have hl : lo < x := hlo
      have hr := wh_ratio (hi-x) (hi-lo)
      rw [wh_sub hx,wh_sub (UInt64.le_iff_toNat_le.mpr ((UInt64.lt_iff_toNat_lt.mp hl).le.trans
        (UInt64.le_iff_toNat_le.mp hx)))] at hr
      have hlt : wh lo < wh x := by
        exact div_lt_div_of_pos_right (by exact_mod_cast UInt64.lt_iff_toNat_lt.mp hl) h_pos
      have hw : wh (ratio (hi-x) (hi-lo)) ≤ 1 := by
        apply le_of_mul_le_mul_right _ (sub_pos.mpr (hlt.trans_le (wh_mono hx)))
        linarith
      constructor
      · apply UInt64.le_iff_toNat_le.mpr
        dsimp only
        rw [d_nat]
        exact_mod_cast (div_le_iff₀ h_pos).mp hw |>.trans_eq (one_mul _)
      · change wh x ≤ wh (ratio (hi-x) (hi-lo)) * wh lo + (1-wh (ratio (hi-x) (hi-lo))) * wh hi
        linarith only [hr]
    · rw [if_neg hlo]
      refine ⟨show d ≤ d by decide,?_⟩
      dsimp only
      rw [wh_d,sub_self,zero_mul,add_zero,one_mul]
      apply wh_mono
      change x ≤ a[(locate a p x (n+1) k)-1].eval p.f
      exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt (fun h => hlo (UInt64.lt_iff_toNat_lt.mpr h)))
  · contradiction

end N18.Harmonic
