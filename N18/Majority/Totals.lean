import N18.Majority.Rates
import N18.Harmonic.Prefix

/-!
# Real interpretation of the stored coefficient arrays
-/
noncomputable section
namespace N18.Majority
open Harmonic (W H V U M wh wv vget get_four wh_scale wv_scale floor_bound h_pos v_pos u_pos u_val h_val v_val m_val allSigns sum_divide)
open Harmonic.Fast

variable {α : Type} {n : ℕ}

@[simp] theorem lookup_fill {α : Type} (f : Place → α) (i : Place) :
    lookup (fillSheet f) i = f i := by
  rcases i with ⟨j,(_|_),(_|_)⟩ <;> simp [lookup,fillSheet]
@[simp] theorem scan_cache (f : Fin n → Place → ℕ) : scan (cache f) = f := by
  funext k i
  simp [scan,cache]
@[simp] theorem table_eq (f : Matrix) : cells (table f) = f := by
  funext i j
  simp [cells,table]

theorem in_indices (i : Place) : i ∈ allPlaces := by
  rcases i with ⟨k,a,b⟩
  apply List.mem_flatMap.mpr
  exact ⟨k,List.mem_finRange _,List.mem_map.mpr
    ⟨(a,b),by cases a <;> cases b <;> decide,rfl⟩⟩

theorem indices_all {f : Place → Bool} (h : allPlaces.all f = true) (i : Place) : f i = true :=
  List.all_eq_true.mp h i (in_indices i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem indices_nodup : allPlaces.Nodup := by decide +kernel
theorem indices_sum [AddCommMonoid α] (f : Place → α) : (allPlaces.map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ indices_nodup,
    show allPlaces.toFinset = Finset.univ by ext i;simpa using in_indices i]

def accum (v : Fin n → Place → ℝ) (k : ℕ) (i : Place) :=
  ∑ j, if j.val < k then v j i else 0

theorem accum_mono {v w : Fin n → Place → ℝ} (h : ∀ k i, v k i ≤ w k i)
    (k : ℕ) (i : Place) : accum v k i ≤ accum w k i := by
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact h _ _
  · exact le_rfl

theorem accum_nn {v : Fin n → Place → ℝ} (h : ∀ k i, 0 ≤ v k i)
    (k : ℕ) (i : Place) : 0 ≤ accum v k i :=
  Finset.sum_nonneg fun j _ => by split;exact h _ _;exact le_rfl

theorem running_eq (a : Volume n) (k : Fin (n+1)) (i : Place) :
    (scan (running a) k i:ℝ) / V = accum (fund a) k.val i := by
  simp only [running,scan_cache,← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange,
    Nat.cast_sum,sum_divide,accum,Nat.cast_ite,Nat.cast_zero,ite_div,zero_div]
  rfl

def coeff (b : Matrix) (i j : Place) : ℝ := (b i j:ℝ) / U
def prob (x : ℕ) : ℝ := (x:ℝ)/M
def percent (x : ℕ) : ℝ := (x:ℝ)/100
def rho (i : Place) : ℝ := (reserveN i:ℝ)/weightDen

theorem coeff_nn (b : Matrix) (i j : Place) : 0 ≤ coeff b i j := by unfold coeff; positivity
theorem prob_nn (x : ℕ) : 0 ≤ prob x := by unfold prob; positivity
theorem percent_nn (x : ℕ) : 0 ≤ percent x := by unfold percent; positivity
theorem percent_le {x : ℕ} (h : x ≤ 100) : percent x ≤ 1 := by
  unfold percent
  rw [div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast h
theorem rho_nn (i : Place) : 0 ≤ rho i := by unfold rho; positivity

abbrev Kernel := Place → Place → ℝ
def augmented (l : Model) (r : ℝ) (i j : Place) : ℝ :=
  coeff (l.mat false) i j + r*prob l.reserve*rho i*rho j

def benefit (l : Model) (δ r : ℝ) (i : Place) :=
  (1-r)*prob l.reserve*(1+δ)*rho i

theorem coeff_matN (l : Model) (p : ℕ) (i j : Place) :
    coeff (cells (matN l p)) i j ≤ augmented l (percent p) i j := by
  simp only [coeff,matN,extraN,table_eq,augmented,Nat.cast_add,add_div]
  apply add_le_add le_rfl
  refine (div_le_div_of_nonneg_right (floor_bound _ (by decide)) u_pos.le).trans_eq ?_
  unfold prob rho percent
  push_cast
  rw [weightDen,m_val,u_val]
  ring

theorem allowance_le (l : Model) (δ : ℕ) {p : ℕ} (hp : p ≤ 100) (i : Place) :
    (allowance l δ p i:ℝ) / H ≤ benefit l (prob δ) (percent p) i := by
  unfold allowance
  refine (div_le_div_of_nonneg_right (floor_bound _ (by decide)) h_pos.le).trans_eq ?_
  unfold benefit prob percent rho
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp]
  push_cast
  rw [weightDen,m_val,h_val]
  ring

theorem book_rate (a : Fin n → Place → ℕ) (k : Fin n) (i : Place) :
    rates (book a) k i ≤ (a k i:ℝ)/H := by
  simp only [rates,book,vget,Vector.getElem_ofFn,get_four]
  exact wh_scale _

end N18.Majority
