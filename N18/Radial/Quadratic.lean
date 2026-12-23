import N18.Radial.Shells

namespace N18.Interpolation.Shells
noncomputable section

variable {K : Type} [Fintype K] {n m : ℕ}

theorem inner_comm (a b : Fin n → ℝ) : inner a b = inner b a := by
  simp only [inner,mul_comm]

theorem square_vec (A : Set K) (v : Fin n → ℝ) (F : K → Fin n → ℝ) :
    normSq (vec A v F) =
      normSq v + 2 * total A (fun i => inner v (F i)) +
        total A (fun i => total A (fun j => inner (F i) (F j))) := by
  have h (x : Fin n → ℝ) : normSq x = inner x x := by simp [normSq,inner,sq]
  rw [h, h, inner_vec, inner_comm, inner_vec]
  have aux (i : K) : inner (vec A v F) (F i) =
      inner v (F i) + total A (fun j => inner (F i) (F j)) := by
    rw [inner_comm, inner_vec, inner_comm (F i) v]
  simp_rw [aux]
  have sum (f g : K → ℝ) : total A (fun i => f i + g i) = total A f + total A g := by
    simp only [total,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [hi]
  rw [sum]
  ring

theorem total_filter (A : Set K) (f : K → ℝ) [DecidablePred (· ∈ A)] :
    total A f = ∑ i ∈ Finset.univ.filter (· ∈ A), f i := by
  simp only [total,Set.indicator,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A <;> simp [hi]

namespace Form
variable (F : Form K n m)

def linear (w : K → ℝ) (i : K) :=
  F.cost i + F.rate * w i + inner F.origin (F.pos i) - inner F.shift (F.neg i)

def pair (w : K → ℝ) (i j : K) :=
  inner (F.pos i) (F.pos j) - inner (F.neg i) (F.neg j) +
    w i * F.slope j + F.slope i * w j

theorem expand (A : Set K) (w : K → ℝ) :
    F.bound A (total A w) =
      (2 * F.offset + normSq F.origin - normSq F.shift) +
      2 * total A (F.linear w) + total A (fun i => total A (F.pair w i)) := by
  classical
  unfold bound X Y charge
  rw [square_vec, square_vec]
  simp only [linear,pair,total_filter,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul]
  ring

/-- Point and pair bounds suffice to compare the cut deficit with the
quadratic form. The two orientations of the offer law need not agree. -/
theorem compares (P : K × K → ℝ) (demand w : K → ℝ)
    (constant : 0 ≤ 2 * F.offset + normSq F.origin - normSq F.shift)
    (single : ∀ i, -demand i ≤ F.linear w i)
    (both : ∀ i j, P (i,j) + P (j,i) ≤ F.pair w i j) (A : Set K) :
    -2 * slack P demand A ≤ F.bound A (total A w) := by
  classical
  let S := Finset.univ.filter (· ∈ A)
  have trap : trapped P A = ∑ i ∈ S, ∑ j ∈ S, P (i,j) := by
    simp only [trapped, Fintype.sum_prod_type, Set.indicator, Set.mem_ofPred_eq, S,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [hi]
  have h : -(total A demand) ≤ total A (F.linear w) := by
    rw [total_filter, total_filter, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => single i
  have g : 2 * trapped P A ≤ total A (fun i => total A (F.pair w i)) := by
    rw [trap,two_mul]
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [total_filter,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => both i j
  rw [expand]
  change -2 * (total A demand - trapped P A) ≤ _
  linarith only [g,h,constant]

theorem of_coefficients (P : K × K → ℝ) (demand w : K → ℝ)
    (constant : 0 ≤ 2 * F.offset + normSq F.origin - normSq F.shift)
    (single : ∀ i, -demand i ≤ F.linear w i)
    (both : ∀ i j, P (i,j) + P (j,i) ≤ F.pair w i j)
    {lo hi R : ℝ} (hlo : F.cover lo R) (hhi : F.cover hi R)
    (A : Set K) (hR : Real.sqrt (normSq (F.X A)) ≤ R)
    (hl : lo ≤ total A w) (hh : total A w ≤ hi) :
    trapped P A ≤ ∑ i, A.indicator demand i :=
  F.cut hlo hhi P demand A hR hl hh (F.compares P demand w constant single both A)

end Form
end
end N18.Interpolation.Shells
