import N18.Radial.Wide

namespace N18.Interpolation.Ranked
noncomputable section

variable {K I R : Type} [Fintype K] [Fintype I] [Fintype R] [LinearOrder R]

def wins (b : Bool) (k l : R) : ℝ :=
  if l < k ∨ (l = k ∧ b = true) then 1 else 0

def cdf (a : K → R → ℝ) (b : Bool) (j : K) (k : R) :=
  ∑ l, a j l * wins b k l

def share (a : K → R → ℝ) (i j : K) :=
  ∑ k, a i k * ((cdf a true j k + cdf a false j k) / 2)

omit [Fintype K] in
theorem cdf_bounds {a : K → R → ℝ} (h : ∀ j k, 0 ≤ a j k)
    (unit : ∀ j, ∑ k, a j k = 1) (b : Bool) (j : K) (k : R) :
    0 ≤ cdf a b j k ∧ cdf a b j k ≤ 1 := by
  constructor
  · refine Finset.sum_nonneg fun l _ => mul_nonneg (h j l) ?_
    unfold wins
    split <;> norm_num
  · rw [← unit j]
    refine Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (h j l) ?_
    unfold wins
    split <;> norm_num

omit [Fintype K] in
theorem share_total {a : K → R → ℝ} (unit : ∀ j, ∑ k, a j k = 1) (i j : K) :
    share a i j + share a j i = 1 := by
  have form (i j : K) : share a i j =
      ∑ k, ∑ l, (a i k * a j l) * ((wins true k l + wins false k l)/2) := by
    simp only [share,cdf,← Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [form,form]
  conv_lhs => rhs; rw [Finset.sum_comm]
  have one : (∑ k, ∑ l, a i k * a j l) = 1 := by
    simp only [← Finset.mul_sum,unit,mul_one]
  rw [← one, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy k l with h|h|h
  · simp [wins,h,h.ne,h.ne',not_lt.mpr h.le]; ring
  · subst l; simp [wins]; ring
  · simp [wins,h,h.ne,h.ne',not_lt.mpr h.le]

/-- A nonnegative factorization of the symmetrized pair weights. A row of
the right factor splits into a capped part and an unrestricted part. -/
structure Kernel (I : Type) [Fintype I] (P : K × K → ℝ) (w : K → ℝ) where
  left : K → I → ℝ
  capped : I → K → ℝ
  free : I → K → ℝ
  ratio : I → ℝ
  offset : I → K → ℝ
  pos : ∀ i l, 0 ≤ left i l
  cap_pos : ∀ l j, 0 ≤ capped l j
  free_pos : ∀ l j, 0 ≤ free l j
  ratio_pos : ∀ l, 0 ≤ ratio l
  offset_pos : ∀ l j, 0 ≤ offset l j
  major : ∀ l j, capped l j ≤ ratio l * w j + offset l j
  pair : ∀ i j, P (i,j) + P (j,i) ≤ ∑ l, left i l * (capped l j + free l j)

namespace Kernel
variable {P : K × K → ℝ} {w : K → ℝ} (F : Kernel I P w) {δ : ℝ}

def bound (δ : ℝ) (f : K → ℝ) (l : I) :=
  min (∑ j, F.capped l j * f j) (F.ratio l * δ + ∑ j, F.offset l j) +
    ∑ j, F.free l j * f j

def value (δ : ℝ) (f : K → ℝ) (i : K) := ∑ l, F.left i l * F.bound δ f l

theorem row_bound (S : Finset K) (hs : ∑ j ∈ S, w j ≤ δ)
    (f : K → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (l : I) :
    ∑ j ∈ S, (F.capped l j + F.free l j) * f j ≤ F.bound δ f l := by
  simp only [bound,add_mul,Finset.sum_add_distrib]
  refine add_le_add (le_min ?_ ?_) ?_
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ => mul_nonneg (F.cap_pos l j) (hf j).1
  · calc
      _ ≤ ∑ j ∈ S, (F.ratio l * w j + F.offset l j) :=
        Finset.sum_le_sum fun j _ => (mul_le_of_le_one_right
          (F.cap_pos l j) (hf j).2).trans (F.major l j)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hs (F.ratio_pos l))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => F.offset_pos l j)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ => mul_nonneg (F.free_pos l j) (hf j).1

theorem value_bound (S : Finset K) (hs : ∑ j ∈ S, w j ≤ δ)
    (f : K → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (i : K) :
    ∑ j ∈ S, (P (i,j) + P (j,i)) * f j ≤ F.value δ f i := by
  calc
    _ ≤ ∑ j ∈ S, (∑ l, F.left i l * (F.capped l j + F.free l j)) * f j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (F.pair i j) (hf j).1
    _ ≤ _ := by
      simp only [Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (F.row_bound S hs f hf l) (F.pos i l)

def pay (δ : ℝ) (a : K → R → ℝ) (i : K) :=
  ∑ k, a i k * ((F.value δ (fun j => cdf a true j k) i +
    F.value δ (fun j => cdf a false j k) i) / 2)

theorem assigned (S : Finset K) (hs : ∑ j ∈ S, w j ≤ δ)
    {a : K → R → ℝ} (ha : ∀ i k, 0 ≤ a i k) (hu : ∀ j, ∑ k, a j k = 1) (i : K) :
    ∑ j ∈ S, (P (i,j) + P (j,i)) * share a i j ≤ F.pay δ a i := by
  simp only [share,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ => ?_
  have e (b : Bool) := F.value_bound S hs (fun j => cdf a b j k)
    (fun j => cdf_bounds ha hu b j k) i
  have eq (j : K) : (P (i,j) + P (j,i)) * (a i k * ((cdf a true j k + cdf a false j k)/2)) =
      a i k * (((P (i,j) + P (j,i)) * cdf a true j k +
        (P (i,j) + P (j,i)) * cdf a false j k)/2) := by ring
  simp only [eq,← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (e true) (e false)) (by norm_num)) (ha i k)

theorem cut {m : K → ℝ} {a : K → R → ℝ} (ha : ∀ i k, 0 ≤ a i k)
    (hu : ∀ j, ∑ k, a j k = 1) (budget : ∀ i, F.pay δ a i ≤ m i)
    (A : Set K) (size : ∑ i, A.indicator w i ≤ δ) :
    trapped P A ≤ ∑ i, A.indicator m i := by
  classical
  let S := Finset.univ.filter (· ∈ A)
  have sum_eq (f : K → ℝ) : ∑ i, A.indicator f i = ∑ i ∈ S, f i := by
    simp only [Set.indicator,S,Finset.sum_filter]
  have trap : trapped P A = ∑ i ∈ S, ∑ j ∈ S, P (i,j) := by
    simp only [trapped,Fintype.sum_prod_type,Set.indicator,Set.mem_ofPred_eq,S,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [hi]
  rw [sum_eq] at size
  rw [trap,sum_eq]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (P (i,j) * share a i j + P (i,j) * share a j i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_add,share_total hu,mul_one]
    _ = ∑ i ∈ S, ∑ j ∈ S, (P (i,j) + P (j,i)) * share a i j := by
      simp only [add_mul,Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => (F.assigned S size ha hu i).trans (budget i)

theorem near_full {m : K → ℝ} {a : K → R → ℝ}
    (balance : ∑ x, P x = ∑ i, m i)
    (ha : ∀ i k, 0 ≤ a i k) (hu : ∀ j, ∑ k, a j k = 1)
    (budget : ∀ i, F.pay δ a i ≤ incidence P i - m i)
    (A : Set K) (size : ∑ i, Aᶜ.indicator w i ≤ δ) :
    trapped P A ≤ ∑ i, A.indicator m i := by
  have h := F.cut (m := fun i => incidence P i - m i) ha hu budget Aᶜ size
  have partition : (∑ i, Aᶜ.indicator (fun j => incidence P j - m j) i) + (∑ i, m i) =
      (∑ i, Aᶜ.indicator (incidence P) i) + ∑ i, A.indicator m i := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ A <;> simp [h]
  linarith only [partition,h,balance,complement_identity P A]

#print axioms cut
#print axioms near_full
end Kernel
end
end N18.Interpolation.Ranked
