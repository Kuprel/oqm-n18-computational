import N18.Radial.SignedLabels

namespace N18.Interpolation.LabelLaw
open MeasureTheory Set
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {b : X → Direction → Bool}

/-- One family of signed preparations. Its first argument permits the
choice of preparation to vary with the input. Its second argument is
the desired pure direction at Bob. -/
structure Pure (μ : Measure X) (b : X → Direction → Bool) where
  density : Direction → Direction → X → ℝ
  integrable : ∀ u w, Integrable (density u w) μ
  aligned : ∀ u w, ∀ᵐ x ∂μ, 0 ≤ density u w x*sign (b x w)
  moment : ∀ u w v, (∫ x, density u w x*sign (b x v) ∂μ) = dot w v

theorem aligned_abs {r : ℝ} {a : Bool} (h : 0 ≤ r * sign a) :
    |r| = r * sign a := by
  cases a <;> simpa [sign] using h

theorem Pure.unit_mass (P : Pure μ b) (u w : Direction) :
    (∫ x, |P.density u w x| ∂μ) = 1 := by
  rw [← dot_self w,← P.moment u w w]
  exact integral_congr_ae ((P.aligned u w).mono fun _ hx => aligned_abs hx)

theorem weight_nonneg {q : ℝ} (h : 1/2 ≤ q) (h' : q < 1) (u : Direction) (a : Bool) :
    0 ≤ prior q u a := by
  rcases h.eq_or_lt with he|he
  · subst q
    norm_num [prior,den,bias]
  exact div_nonneg (den_pos he h' _ _).le (by norm_num)

theorem weights {p q r t : ℝ} (he : p = blend t q r) (u : Direction) (a : Bool) :
    (1-t)*prior q u a + t*prior r u a = prior p u a := by
  rw [he]
  unfold prior den bias blend
  ring

variable {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1) (P R : Pure μ b) (q r t : ℝ)

def mixedPrep (u : Direction) (a : Bool) (x : X) :=
  let w := conditional h h' u a
  ((1-t)*prior q u a)*P.density u w x + (t*prior r u a)*R.density u w x

theorem mixedPrep_int (u : Direction) (a : Bool) : Integrable (mixedPrep h h' P R q r t u a) μ :=
  ((P.integrable u (conditional h h' u a)).const_mul _).add
    ((R.integrable u (conditional h h' u a)).const_mul _)

theorem mixedPrep_aligned (hq : 1/2 ≤ q) (hq' : q < 1) (hr : 1/2 ≤ r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (u : Direction) (a : Bool) :
    ∀ᵐ x ∂μ, 0 ≤ mixedPrep h h' P R q r t u a x * sign (b x (conditional h h' u a)) := by
  let w := conditional h h' u a
  filter_upwards [P.aligned u w,R.aligned u w] with x h₁ h₂
  unfold mixedPrep
  dsimp only
  rw [add_mul,mul_assoc ((1-t)*_),mul_assoc (t*_)]
  exact add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht')
    (weight_nonneg hq hq' u a)) h₁) (mul_nonneg (mul_nonneg ht (weight_nonneg hr hr' u a)) h₂)

theorem mixedPrep_moment (he : p = blend t q r)
    (hb : ∀ v, Measurable fun x => b x v) (u v : Direction) (a : Bool) :
    (∫ x, mixedPrep h h' P R q r t u a x * sign (b x v) ∂μ) =
      prior p u a * dot (conditional h h' u a) v := by
  let w := conditional h h' u a
  have i₁ := sign_integrable (P.integrable u w) (hb v)
  have i₂ := sign_integrable (R.integrable u w) (hb v)
  simp only [mixedPrep, add_mul, mul_assoc ((1-t)*prior q u a), mul_assoc (t*prior r u a)]
  rw [integral_add (i₁.const_mul _) (i₂.const_mul _),
    integral_const_mul, integral_const_mul, P.moment, R.moment, ← add_mul,weights he]

/-- The response sign in the very direction being prepared is
deterministic. This also certifies the normalization. -/
theorem mixedPrep_mass (he : p = blend t q r)
    (hq : 1/2 ≤ q) (hq' : q < 1) (hr : 1/2 ≤ r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hb : ∀ v, Measurable fun x => b x v) (u : Direction) (a : Bool) :
    (∫ x, |mixedPrep h h' P R q r t u a x| ∂μ) = prior p u a := by
  have m := mixedPrep_moment h h' P R q r t he hb u (conditional h h' u a) a
  rw [dot_self,mul_one] at m
  exact (integral_congr_ae
    ((mixedPrep_aligned h h' P R q r t hq hq' hr hr' ht ht' u a).mono
      fun _ hx => aligned_abs hx)).trans m

/-- The common offer law can be interpolated between any two endpoints.
The two preparations use the conditional direction at the target state. -/
theorem of_pure {ν : Measure ((X × Bool) × (X × Bool))}
    (J L : (X × Bool) × (X × Bool) → ℝ)
    (he : p = blend t q r)
    (hq : 1/2 ≤ q) (hq' : q < 1) (hr : 1/2 ≤ r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hj : Integrable J ν) (hl : Integrable L ν) (hj' : 0 ≤ᵐ[ν] J) (hl' : 0 ≤ᵐ[ν] L)
    (j1 : ∫ x, J x ∂ν = 1) (l1 : ∫ x, L x ∂ν = 1)
    (hb : ∀ v, Measurable fun x => b x v)
    (cuts : ∀ u, ∀ A : Set (X × Bool), MeasurableSet A →
       (∫ x in A ×ˢ A, blend t (J x) (L x) ∂ν) ≤ ∫ x in A,
         split (mixedPrep h h' P R q r t u true) x +
         split (mixedPrep h h' P R q r t u false) x ∂both μ) :
    OneBit p := by
  have hi : Integrable (fun x => blend t (J x) (L x)) ν :=
    (hj.const_mul _).add (hl.const_mul _)
  refine of_signed h h' _ _ b hi ?_ ?_ (mixedPrep_int h h' P R q r t)
    (mixedPrep_mass h h' P R q r t he hq hq' hr hr' ht ht' hb) hb
    (mixedPrep_moment h h' P R q r t he hb) cuts
  · filter_upwards [hj',hl'] with x hx hy
    exact blend_nonneg ht ht' hx hy
  · unfold blend
    rw [integral_add (hj.const_mul _) (hl.const_mul _),integral_const_mul,
      integral_const_mul,j1,l1]
    ring

end
end N18.Interpolation.LabelLaw
