import N18.Harmonic.Demand

/-!
# Real interpretation of the stored coefficient arrays
-/
noncomputable section
namespace N18.Harmonic
open Fast

variable {α : Type} {n : ℕ}

@[simp] theorem storeFin_eq (f : Fin n → α) : storeFin f = f := by
  funext j
  simp [storeFin]
@[simp] theorem storeTwo_eq (f : Bool → α) : storeTwo f = f := by
  funext j
  cases j <;> rfl
@[simp] theorem storeIx_eq (f : Ix → α) : storeIx f = f := by
  funext j
  simp [storeIx]
@[simp] theorem cache_eq (f : Fin n → Ix → ℕ) : cache f = f := by simp [cache]
@[simp] theorem table_eq (f : Mat) : table f = f := by simp [table]

theorem in_indices (i : Ix) : i ∈ indices := by
  rcases i with ⟨k,a,b⟩
  apply List.mem_flatMap.mpr
  exact ⟨k,List.mem_finRange _,List.mem_map.mpr
    ⟨(a,b),by cases a <;> cases b <;> decide,rfl⟩⟩

theorem indices_all {f : Ix → Bool} (h : indices.all f = true) (i : Ix) : f i = true :=
  List.all_eq_true.mp h i (in_indices i)

theorem indices_nodup : indices.Nodup := by decide +kernel
theorem indices_sum [AddCommMonoid α] (f : Ix → α) : (indices.map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ indices_nodup,
    show indices.toFinset = Finset.univ by ext i;simpa using in_indices i]

theorem sum_divide {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    (∑ i, f i)/c = ∑ i, f i/c := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

def accum (v : Fin n → Ix → ℝ) (k : ℕ) (i : Ix) :=
  ∑ j, if j.val < k then v j i else 0

theorem accum_mono {v w : Fin n → Ix → ℝ} (h : ∀ k i, v k i ≤ w k i)
    (k : ℕ) (i : Ix) : accum v k i ≤ accum w k i := by
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact h _ _
  · exact le_rfl

theorem accum_nn {v : Fin n → Ix → ℝ} (h : ∀ k i, 0 ≤ v k i)
    (k : ℕ) (i : Ix) : 0 ≤ accum v k i :=
  Finset.sum_nonneg fun j _ => by split;exact h _ _;exact le_rfl

theorem running_eq (a : Book n) (k : Fin (n+1)) (i : Ix) :
    (running a k i:ℝ) / V = accum (fund a) k.val i := by
  simp only [running,cache_eq,← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange,
    Nat.cast_sum,sum_divide,accum,Nat.cast_ite,Nat.cast_zero,ite_div,zero_div]
  rfl

def coeff (b : Mat) (i j : Ix) : ℝ := (b i j:ℝ) / U
def prob (x : ℕ) : ℝ := (x:ℝ)/M
def percent (x : ℕ) : ℝ := (x:ℝ)/100
def rho (i : Ix) : ℝ := (reserve i:ℝ)/Q

theorem coeff_nn (b : Mat) (i j : Ix) : 0 ≤ coeff b i j := by unfold coeff; positivity
theorem prob_nn (x : ℕ) : 0 ≤ prob x := by unfold prob; positivity
theorem percent_nn (x : ℕ) : 0 ≤ percent x := by unfold percent; positivity
theorem percent_le {x : ℕ} (h : x ≤ 100) : percent x ≤ 1 := by
  unfold percent
  rw [div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast h
theorem rho_nn (i : Ix) : 0 ≤ rho i := by unfold rho; positivity

abbrev Matrix := Ix → Ix → ℝ
def augmented (l : Law) (r : ℝ) (i j : Ix) : ℝ :=
  coeff (l.mat false) i j + r*prob l.eps*rho i*rho j

def benefit (l : Law) (δ r : ℝ) (i : Ix) :=
  (1-r)*prob l.eps*(1+δ)*rho i

theorem coeff_matN (l : Law) (p : ℕ) (i j : Ix) :
    coeff (matN l p) i j ≤ augmented l (percent p) i j := by
  simp only [coeff,matN,extraN,table_eq,augmented,Nat.cast_add,add_div]
  apply add_le_add le_rfl
  refine (div_le_div_of_nonneg_right (floor_bound _ (by decide)) u_pos.le).trans_eq ?_
  unfold prob rho percent
  push_cast
  rw [q_val,m_val,u_val]
  ring

theorem allowance_le (l : Law) (δ : ℕ) {p : ℕ} (hp : p ≤ 100) (i : Ix) :
    (allowance l δ p i:ℝ) / H ≤ benefit l (prob δ) (percent p) i := by
  unfold allowance
  refine (div_le_div_of_nonneg_right (floor_bound _ (by decide)) h_pos.le).trans_eq ?_
  unfold benefit prob percent rho
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp]
  push_cast
  rw [q_val,m_val,h_val]
  ring

theorem book_rate (a : Fin n → Ix → ℕ) (k : Fin n) (i : Ix) :
    rates (book a) k i ≤ (a k i:ℝ)/H := by
  simp only [rates,book,vget,Vector.getElem_ofFn,get_four]
  exact wh_scale _

end N18.Harmonic
