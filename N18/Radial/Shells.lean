import N18.Radial.Symmetry

namespace N18.Interpolation.Shells
noncomputable section

def normSq {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2
def inner {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

theorem normSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dual_bound {n : ℕ} (v y : Fin n → ℝ) :
    0 ≤ normSq v + 2 * inner y v + normSq y := by
  have h : 0 ≤ ∑ i, (v i + y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold normSq inner
  simp only [add_sq, Finset.sum_add_distrib] at h
  convert h using 2
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem aligned {n : ℕ} (v : Fin n → ℝ) :
    ∃ u : Fin n → ℝ, normSq u ≤ 1 ∧ inner u v = Real.sqrt (normSq v) := by
  let r := Real.sqrt (normSq v)
  have hs : r^2 = normSq v := Real.sq_sqrt (normSq_nonneg v)
  by_cases hz : r = 0
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [normSq]
    · change inner _ _ = r
      simp [inner,hz]
  · refine ⟨fun i => v i / r, ?_, ?_⟩
    · simp only [normSq, div_pow, ← Finset.sum_div]
      change normSq v / r^2 ≤ 1
      rw [← hs, div_self (pow_ne_zero _ hz)]
    · change (∑ i, v i / r * v i) = r
      simp only [div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
      change normSq v / r = r
      rw [← hs, sq, mul_div_cancel_right₀ _ hz]

variable {K : Type} [Fintype K] {n m : ℕ}

def total (A : Set K) (f : K → ℝ) : ℝ := ∑ i, A.indicator f i

def vec (A : Set K) (v : Fin n → ℝ) (F : K → Fin n → ℝ) (j : Fin n) : ℝ :=
  v j + total A (fun i => F i j)

theorem inner_vec (A : Set K) (u v : Fin n → ℝ) (F : K → Fin n → ℝ) :
    inner u (vec A v F) = inner u v + total A (fun i => inner u (F i)) := by
  simp only [inner,vec,total,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A <;> simp [hi]

/-- The two blocks encode the positive and negative squares in a bound
on twice the cut deficit. Its remaining terms are affine in the mass z. -/
structure Form (K : Type) (n m : ℕ) where
  origin : Fin n → ℝ
  pos : K → Fin n → ℝ
  shift : Fin m → ℝ
  neg : K → Fin m → ℝ
  cost : K → ℝ
  slope : K → ℝ
  offset : ℝ
  rate : ℝ

namespace Form

variable (F : Form K n m)

def X (A : Set K) := vec A F.origin F.pos
def Y (A : Set K) := vec A F.shift F.neg
def charge (A : Set K) (z : ℝ) :=
  F.offset + total A F.cost + z * (F.rate + total A F.slope)

def bound (A : Set K) (z : ℝ) :=
  2 * F.charge A z + normSq (F.X A) - normSq (F.Y A)

/-- Each term is maximized separately over the two choices for membership. -/
def price (z a : ℝ) (u : Fin n → ℝ) (y : Fin m → ℝ) :=
  F.offset + z * F.rate + a * inner u F.origin + inner y F.shift +
    ∑ i, max (F.cost i + z * F.slope i + a * inner u (F.pos i) + inner y (F.neg i)) 0

theorem price_le (A : Set K) (z a : ℝ) (u : Fin n → ℝ) (y : Fin m → ℝ) :
    F.charge A z + a * inner u (F.X A) + inner y (F.Y A) ≤ F.price z a u y := by
  have h : total A F.cost + z * total A F.slope + a * total A (fun i => inner u (F.pos i)) +
      total A (fun i => inner y (F.neg i)) ≤
      ∑ i, max (F.cost i + z * F.slope i + a * inner u (F.pos i) + inner y (F.neg i)) 0 := by
    simp only [total,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [hi]
  rw [X, Y, inner_vec, inner_vec]
  unfold charge price
  linarith only [h]

def cover (z R : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ R → ∃ a d : ℝ, (r-a)^2 ≤ d^2 ∧
    ∀ u : Fin n → ℝ, normSq u ≤ 1 →
      ∃ y : Fin m → ℝ, 2 * F.price z a u y + normSq y ≤ a^2 - d^2

theorem at_endpoint {z R : ℝ} (H : F.cover z R) (A : Set K)
    (hR : Real.sqrt (normSq (F.X A)) ≤ R) : F.bound A z ≤ 0 := by
  obtain ⟨u,hu,he⟩ := aligned (F.X A)
  obtain ⟨a,d,hd,hs⟩ := H _ (Real.sqrt_nonneg _) hR
  obtain ⟨y,hy⟩ := hs u hu
  have h := F.price_le A z a u y
  rw [he] at h
  have hsq := Real.sq_sqrt (normSq_nonneg (F.X A))
  unfold bound
  linarith only [h,hy,hd,hsq,dual_bound (F.Y A) y]

theorem interval {lo hi z R : ℝ} (hlo : F.cover lo R) (hhi : F.cover hi R)
    (A : Set K) (hR : Real.sqrt (normSq (F.X A)) ≤ R)
    (hl : lo ≤ z) (hh : z ≤ hi) : F.bound A z ≤ 0 := by
  have h := F.at_endpoint hlo A hR
  have g := F.at_endpoint hhi A hR
  unfold bound charge at *
  rcases le_total 0 (F.rate + total A F.slope) with hn | hn
  · linarith only [g, mul_le_mul_of_nonneg_right hh hn]
  · linarith only [h, mul_le_mul_of_nonpos_right hl hn]

theorem cut {lo hi z R : ℝ} (hlo : F.cover lo R) (hhi : F.cover hi R)
    (P : K × K → ℝ) (demand : K → ℝ) (A : Set K)
    (hR : Real.sqrt (normSq (F.X A)) ≤ R)
    (hl : lo ≤ z) (hh : z ≤ hi)
    (h : -2 * slack P demand A ≤ F.bound A z) :
    trapped P A ≤ ∑ i, A.indicator demand i := by
  have h' := h.trans (F.interval hlo hhi A hR hl hh)
  unfold slack at h'
  linarith only [h']

end Form

/-- A quadratic upper bound on the positive part with a movable contact point. -/
theorem hinge_square (x r d : ℝ) (hd : 0 < r+d) :
    max (x-r) 0 ≤ (x+d)^2 / (4*(r+d)) := by
  apply (le_div_iff₀ (by linarith only [hd] : (0:ℝ) < 4*(r+d))).2
  rcases le_total r x with hx | hx
  · rw [max_eq_left (sub_nonneg.mpr hx)]
    nlinarith only [sq_nonneg (x-2*r-d)]
  · rw [max_eq_right (sub_nonpos.mpr hx), zero_mul]
    exact sq_nonneg _

/-- If the second contact lies beyond an available upper bound M,
lower the coefficient until the parabola is exact at M. -/
theorem hinge_endpoint (x r d M : ℝ) (hx : x ≤ M) (hr : r < M)
    (hd : M ≤ 2*r+d) :
    max (x-r) 0 ≤ ((M-r)/(M+d)^2)*(x+d)^2 := by
  have h0 : 0 < M+d := by linarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos h0 2)).2
  rcases le_total r x with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have h₁ : (M-r)^2 ≤ (r+d)^2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right hx r) (sub_nonneg.mpr hr.le)
    have h₃ : 0 ≤ (r+d)^2 - (M-r)*(x-r) := by linarith only [h₁,h₂]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) h₃]
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    exact mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg _)

theorem hinge_flip (x r : ℝ) : max (x-r) 0 = (x-r) + max (-x-(-r)) 0 := by
  rcases le_total x r with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (by linarith : 0 ≤ -x-(-r))]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (by linarith : -x-(-r) ≤ 0), add_zero]

/-- A multiplier and a sum of squares certify the upper bound on the unit ball. -/
theorem sphere_bound {n k : ℕ} (value : (Fin n → ℝ) → ℝ)
    (M t : ℝ) (ht : 0 ≤ t) (L : (Fin n → ℝ) → Fin k → ℝ)
    (h : ∀ u, value u + normSq (L u) ≤ M + t * (normSq u - 1))
    (u : Fin n → ℝ) (hu : normSq u ≤ 1) :
    value u ≤ M := by
  have hn := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hu)
  linarith only [h u, normSq_nonneg (L u), hn]

end
end N18.Interpolation.Shells
