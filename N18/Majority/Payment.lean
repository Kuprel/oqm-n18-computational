import N18.Majority.Totals

/-!
# Checking both tables of level payments
-/
noncomputable section
namespace N18.Majority

open Harmonic (H U V h_pos u_pos v_pos floor_bound sum_divide u_val v_val h_val)
open Harmonic.Fast
variable {n : ℕ}

def south (B : Kernel) (v : Fin n → Place → ℝ) (l : Fin (n+1)) (i : Place) :=
  ∑ j, B j i * accum v l.val j

def mix (A : Kernel) (γ : ℝ) (i j : Place) := γ*A i j + (1-γ)*A j i

def north (A B : Kernel) (γ : ℝ) (v : Fin n → Place → ℝ) (w : Fin (n+1) → Place → ℝ)
    (k : Fin n) (i : Place) :=
  ∑ j, (mix A γ i j * accum v (k.val+1) j +
    mix A γ j i * accum v k.val j + B i j * accum w (k.val+1) j)

theorem south_charge (B : Matrix) (a : Volume n) (k : Fin (n+1)) (i : Place) :
    rates (limits (trans B) (scan (running a))) k i ≤ south (coeff B) (fund a) k i := by
  unfold limits
  refine (book_rate _ k i).trans ?_
  simp only [dotN,indices_sum,trans]
  refine (div_le_div_of_nonneg_right (floor_bound _ (by decide)) h_pos.le).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_sum, Nat.cast_mul,Finset.sum_mul,sum_divide,sum_divide,south]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul,coeff,← running_eq a k j]
  rw [v_val,h_val,u_val]
  ring

theorem amount_bound (A B : Matrix) (v : Volume n) (w : Volume (n+1))
    {tie : ℕ} (ht : tie ≤ 100) (k : Fin n) (i : Place) :
    (amount A B (scan (running v) k.succ) (scan (running v) k.castSucc)
      (scan (running w) k.succ.castSucc) tie i:ℝ)/H ≤
    north (coeff A) (coeff B) (percent tie) (fund v) (fund w) k i := by
  unfold amount
  rw [indices_sum]
  refine (div_le_div_of_nonneg_right (floor_bound _ (by decide)) h_pos.le).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_sum,Finset.sum_mul,sum_divide,sum_divide,north]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.val_succ k,← running_eq v k.succ j,← Fin.val_castSucc k,← running_eq v k.castSucc j,
    ← Fin.val_castSucc k.succ,← running_eq w k.succ.castSucc j]
  unfold mix percent coeff
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_ofNat,v_val,h_val,u_val]
  ring

theorem north_charge (l : Model) (δ tie p : ℕ) (v : Volume n) (w : Volume (n+1))
    (a : Volume n) (ht : tie ≤ 100) (hp : p ≤ 100) (k : Fin n) (i : Place)
    (h : testLevel l (cells (matN l p)) (cells (matS l)) δ tie p a (scan (running v)) (scan (running w)) k i = true) :
    rates a k i ≤ 1 + benefit l (prob δ) (percent p) i +
      north (coeff (cells (matN l p))) (coeff (cells (matS l))) (percent tie) (fund v) (fund w) k i := by
  have h₀ : massAt a k i ≤ H + allowance l δ p i +
      amount (cells (matN l p)) (cells (matS l)) (scan (running v) k.succ)
        (scan (running v) k.castSucc) (scan (running w) k.succ.castSucc) tie i := by
    simp only [testLevel,Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.elim (fun q => q.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))) id
  change (massAt a k i:ℝ)/H ≤ _
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₀) h_pos.le).trans ?_
  rw [Nat.cast_add,Nat.cast_add,add_div,add_div,div_self h_pos.ne']
  exact add_le_add (add_le_add le_rfl (allowance_le _ _ hp i)) (amount_bound _ _ v w ht k i)

theorem mix_nn {A : Kernel} {γ : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (i j : Place) : 0 ≤ mix A γ i j :=
  add_nonneg (mul_nonneg hg (ha i j)) (mul_nonneg (sub_nonneg.mpr hg') (ha j i))

theorem north_mono {A A' B : Kernel} {γ : ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (ha' : ∀ i j, A i j ≤ A' i j) (hb : ∀ i j, 0 ≤ B i j)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {v v' : Fin n → Place → ℝ} {w w' : Fin (n+1) → Place → ℝ}
    (hv : ∀ k i, 0 ≤ v k i) (hv' : ∀ k i, v k i ≤ v' k i) (hw' : ∀ k i, w k i ≤ w' k i)
    (k : Fin n) (i : Place) : north A B γ v w k i ≤ north A' B γ v' w' k i := by
  have e (i j : Place) : mix A γ i j ≤ mix A' γ i j :=
    add_le_add (mul_le_mul_of_nonneg_left (ha' i j) hg)
      (mul_le_mul_of_nonneg_left (ha' j i) (sub_nonneg.mpr hg'))
  have d (i j : Place) : 0 ≤ mix A' γ i j := (mix_nn ha hg hg' i j).trans (e i j)
  exact Finset.sum_le_sum fun j _ => add_le_add (add_le_add
    (mul_le_mul (e i j) (accum_mono hv' _ _) (accum_nn hv _ _) (d i j))
    (mul_le_mul (e j i) (accum_mono hv' _ _) (accum_nn hv _ _) (d j i)))
    (mul_le_mul_of_nonneg_left (accum_mono hw' _ _) (hb i j))

theorem south_mono {B : Kernel} (hb : ∀ i j, 0 ≤ B i j)
    {v v' : Fin n → Place → ℝ} (hv : ∀ k i, v k i ≤ v' k i) (k : Fin (n+1)) (i : Place) :
    south B v k i ≤ south B v' k i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (accum_mono hv _ _) (hb j i)

end N18.Majority
