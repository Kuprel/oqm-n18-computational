import N18.Radial.Clipped

namespace N18.Interpolation.Ranked.Kernel
noncomputable section

variable {K I R : Type} [Fintype K] [Fintype I] [Fintype R] [LinearOrder R]
  {P : K × K → ℝ} {w : K → ℝ} (F : Kernel I P w)
  {s : K → ℝ} {δ : ℝ}

/-- Retain a fraction of the mass of each vertex. -/
def restrict (h : ∀ i, 0 ≤ s i) :
    Kernel I (fun p => s p.1 * s p.2 * P p) (fun i => s i * w i) where
  left i a := s i * F.left i a
  capped a i := s i * F.capped a i
  free a i := s i * F.free a i
  ratio := F.ratio
  offset a i := s i * F.offset a i
  pos i a := mul_nonneg (h i) (F.pos i a)
  cap_pos a i := mul_nonneg (h i) (F.cap_pos a i)
  free_pos a i := mul_nonneg (h i) (F.free_pos a i)
  ratio_pos := F.ratio_pos
  offset_pos a i := mul_nonneg (h i) (F.offset_pos a i)
  major a i := by
    refine (mul_le_mul_of_nonneg_left (F.major a i) (h i)).trans_eq ?_
    ring
  pair i j := by
    dsimp
    rw [mul_comm (s j) (s i),← mul_add]
    refine (mul_le_mul_of_nonneg_left (F.pair i j) (mul_nonneg (h i) (h j))).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem restrict_bound (h : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1)
    {f : K → ℝ} (hf : ∀ i, 0 ≤ f i) (a : I) :
    (F.restrict h).bound δ f a ≤ F.bound δ f a := by
  simp only [bound,restrict]
  refine add_le_add (min_le_min ?_ (add_le_add le_rfl ?_)) ?_
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (F.cap_pos a i) (hu i)) (hf i)
  · exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (F.offset_pos a i) (hu i)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (F.free_pos a i) (hu i)) (hf i)

theorem restrict_value (h : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1)
    {f : K → ℝ} (hf : ∀ i, 0 ≤ f i) (i : K) :
    (F.restrict h).value δ f i ≤ s i * F.value δ f i := by
  unfold value
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (F.restrict_bound h hu hf a)
    (mul_nonneg (h i) (F.pos i a))

theorem fractional {m : K → ℝ} {a : K → R → ℝ}
    (ha : ∀ i k, 0 ≤ a i k) (unit : ∀ j, ∑ k, a j k = 1)
    (budget : ∀ i, F.pay δ a i ≤ m i)
    (h : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1) (size : ∑ i, s i * w i ≤ δ) :
    ∑ p : K × K, s p.1 * s p.2 * P p ≤ ∑ i, s i * m i := by
  have v (i : K) (k : R) (b : Bool) :=
    F.restrict_value (δ := δ) h hu (f := fun j => cdf a b j k)
      (fun j => (cdf_bounds ha unit b j k).1) i
  have enough (i : K) : (F.restrict h).pay δ a i ≤ s i * m i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (budget i) (h i))
    unfold pay
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add (v i k true) (v i k false)) (by norm_num : (0:ℝ) ≤ 2))
      (ha i k)) ?_
    exact le_of_eq (by ring)
  have r := (F.restrict h).cut ha unit enough Set.univ (by simpa using size)
  simpa [trapped] using r

/-- A family of response tables can share a grid vertex. C k j is
the fraction of vertex j assigned to table k. -/
theorem tables {T : Type} [Fintype T] {m : K → ℝ} {a : K → R → ℝ}
    (ha : ∀ i k, 0 ≤ a i k) (unit : ∀ j, ∑ k, a j k = 1)
    (budget : ∀ i, F.pay δ a i ≤ m i)
    (C : T → K → ℝ) (pos : ∀ x i, 0 ≤ C x i) (total : ∀ i, ∑ x, C x i ≤ 1)
    {U : T × T → ℝ} {r b : T → ℝ}
    (pair : ∀ x y, U (x,y) ≤ ∑ p : K × K, C x p.1 * C y p.2 * P p)
    (weight : ∀ x, ∑ i, C x i * w i ≤ b x) (fees : ∀ x, ∑ i, C x i * m i ≤ r x)
    (B : Set T) (size : ∑ x, B.indicator b x ≤ δ) :
    trapped U B ≤ ∑ x, B.indicator r x := by
  classical
  let S := Finset.univ.filter (· ∈ B)
  let e (i : K) := ∑ x ∈ S, C x i
  have zero (i : K) : 0 ≤ e i := Finset.sum_nonneg fun x _ => pos x i
  have cap (i : K) : e i ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun x _ _ => pos x i).trans (total i)
  have rev (f : K → ℝ) (g : T → ℝ) (h : ∀ x, ∑ i, C x i * f i ≤ g x) :
      ∑ i, e i * f i ≤ ∑ x, B.indicator g x := by
    have z : ∑ x, B.indicator g x = ∑ x ∈ S, g x := by
      simp [S,Finset.sum_filter,Set.indicator]
    rw [z]
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => h x
  have h := F.fractional ha unit budget zero cap ((rev w b weight).trans size)
  have u : trapped U B = ∑ x ∈ S, ∑ y ∈ S, U (x,y) := by
    simp only [trapped,Fintype.sum_prod_type,Set.indicator,S,Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases e : x ∈ B <;> simp [e]
  rw [u]
  refine le_trans ?_ (h.trans (rev m r fees))
  refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => pair x y) ?_
  apply le_of_eq
  simp only [e,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

#print axioms fractional
#print axioms tables
end
end N18.Interpolation.Ranked.Kernel
